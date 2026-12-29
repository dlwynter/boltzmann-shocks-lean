import Shock.Damped
import Shock.LocalFlight

/-! Inversion for variable damping, by a constant reference
resolvent and a norm-convergent feedback series. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

def Multiplies (r : ℝ → V → ℝ) (A : Op) :=
  ∀ f x v, evalW (A f) x v = r x v * evalW f x v

variable {r : ℝ → V → ℝ} {c L : ℝ} {T : Op}

theorem multiplier_exists (hr : Continuous (Function.uncurry r))
    (hL : 0 ≤ L) (hb : ∀ x v, |r x v| ≤ L) :
    ∃ A : Op, Multiplies r A ∧ ‖A‖ ≤ L ∧ LocalOperator A := by
  let K (F : Path) (x : ℝ) (v : V) := r x v * evalW F x v
  have hw (F x v) : |K F x v| ≤ L*|evalW F x v| := by
    rw [show K F x v = _ from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)
  have hh (F) : Field (K F) := by
    refine ⟨hr.mul (continuous_evalW _),?_⟩
    intro x
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (g :=
      fun p : ℝ × V => L * |evalW F p.1 p.2|) ?_
    · rw [Real.norm_eq_abs]; exact hw F p.1 p.2
    simpa only [abs_zero,mul_zero] using! (evalW_decays F x).abs.const_mul L
  obtain ⟨A,hA,he⟩ := build_op hL hh (fun f x v => (hw _ _ _).trans
    (mul_le_mul_of_nonneg_left (evalW_bound _ _ _) hL)) (fun s t f g x v => by
      simp only [K,evalW_lin]; ring)
  refine ⟨A,he,hA,local_of_pointwise A hL fun f x => norm_of_coord (by positivity) fun v => ?_⟩
  change |evalW (A f) x v| ≤ _
  rw [he]
  exact (hw _ _ _).trans (mul_le_mul_of_nonneg_left (coord_le _ _) hL)

structure Damping (r : ℝ → V → ℝ) (c L : ℝ) : Prop where
  cont : Continuous (Function.uncurry r)
  pos : 0 < c
  range : ∀ x v, r x v ∈ Icc c L

structure Solves (r : ℝ → V → ℝ) (T : Op) : Prop where
  localOp : LocalOperator T
  along : ∀ (F : Path) (v : V), AlongFlight (drift v) (fun x => evalW (T F) x v)
    (fun x => evalW F x v - r x v * evalW (T F) x v)

theorem Damping.le (h : Damping r c L) : c ≤ L := (h.range 0 0).1.trans (h.range 0 0).2
theorem Damping.slice (h : Damping r c L) (v) : Continuous (fun x => r x v) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

theorem Damping.solve (h : Damping r c L) : ∃ T : Op, Solves r T := by
  have hc := h.pos
  have hL := hc.trans_le h.le
  obtain ⟨J,hj⟩ := free_exists hL
  let b x v := L - r x v
  have hb : Continuous (Function.uncurry b) := continuous_const.sub h.cont
  obtain ⟨A,hA,hb',ha'⟩ := multiplier_exists hb (sub_nonneg.mpr h.le)
    (fun x v => by unfold b; rw [abs_of_nonneg (sub_nonneg.mpr (h.range x v).2)]
                   exact sub_le_sub_left (h.range x v).1 _)
  have hn : ‖J*A‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ((mul_le_mul hj.1 hb' (norm_nonneg _) (by positivity)).trans_lt ?_)
    rw [inv_mul_lt_iff₀ hL]; linarith
  let T := resolvent (J*A) hn * J
  have he : T - J*A*T = J := by
    have hx : (1-J*A)*T = J := by unfold T; rw [← mul_assoc,resolvent_left,one_mul]
    simpa only [sub_mul,one_mul] using hx
  refine ⟨T,(((hj.localOp hL).mul ha').resolvent hn).mul (hj.localOp hL),?_⟩
  intro F v
  let G := F + A (T F)
  have hg : T F = J G := by
    have hx := DFunLike.congr_fun he F
    change T F - J (A (T F)) = J F at hx
    rw [sub_eq_iff_eq_add] at hx
    rw [show G = _ from rfl,map_add]; exact hx
  intro x
  have h₁ := flight_deriv hL (evalW_cont G v) (fun z => evalW_bound G z v) (drift v) x
  have hh (y) : evalW (T F) y v = flight (drift v) L (fun z => evalW G z v) y := by
    rw [hg,hj.2]; rfl
  simp_rw [hh]
  refine h₁.congr_deriv ?_
  have hx : evalW G x v = evalW F x v + (L-r x v) * evalW (T F) x v := by
    unfold G; rw [evalW_add,hA]
  rw [← hh x,hx]; ring

theorem Solves.balance (ht : Solves r T) (h : Damping r c L) (F : Path) (v : V)
    {a b : ℝ} (hab : a < b) :
    drift v * (evalW (T F) b v - evalW (T F) a v) =
      ∫ x in a..b, evalW F x v - r x v * evalW (T F) x v :=
  ((along_iff_balance ((evalW_cont F v).sub ((h.slice v).mul (evalW_cont (T F) v)))).mp
    (ht.along F v)).1 a b hab

theorem Solves.compare (ht : Solves r T) (h : Damping r c L) {F : Path}
    {v : V} {d : ℝ} (hd : 0 ≤ d) (hb : ∀ y, |evalW F y v| ≤ r y v * d) (x : ℝ) :
    |evalW (T F) x v| ≤ d := by
  let y (t) := x - drift v * t
  let z (t) := evalW (T F) (y t) v
  let b (t) := r (y t) v
  let f (t) := evalW F (y t) v
  have hc : Continuous b := (h.slice v).comp (by unfold y; fun_prop)
  have hl (t) : c ≤ b t := (h.range _ _).1
  have he (t) : HasDerivAt z (b t * z t - f t) t := by
    have hu : HasDerivAt (fun s => evalW (T F) (y t - drift v*s) v) (b t * z t - f t) (t-t) := by
      rw [sub_self,← neg_sub]; exact ht.along F v (y t)
    have hx := hu.comp_of_eq t ((hasDerivAt_id' t).sub_const t) rfl
    simp only [mul_one] at hx
    refine hx.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change evalW (T F) (x-drift v*u) v = evalW (T F) (x-drift v*t-drift v*(u-t)) v
    ring_nf
  have hu (t) : |z t| ≤ ‖T F‖ := evalW_bound _ _ _
  have h₁ := damped_comparison (z := fun t => z t-d) (k := fun t => f t-b t*d)
    h.pos le_rfl (norm_nonneg (T F)) (fun t => by linarith only [hd,(abs_le.mp (hu t)).2]) hc hl
    (fun t _ => by rw [zero_mul]; exact sub_nonpos.mpr ((le_abs_self _).trans (hb _)))
    (fun t => ((he t).sub_const d).congr_deriv (by ring))
  have h₂ := damped_comparison (z := fun t => -z t-d) (k := fun t => -f t-b t*d)
    h.pos le_rfl (norm_nonneg (T F)) (fun t => by linarith only [hd,(abs_le.mp (hu t)).1]) hc hl
    (fun t _ => by rw [zero_mul]; exact sub_nonpos.mpr ((neg_le_abs _).trans (hb _)))
    (fun t => ((he t).neg.sub_const d).congr_deriv (by ring))
  simp only [z,y,mul_zero,sub_zero,zero_div,zero_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Solves.increment (ht : Solves r T) (h : Damping r c L) (F : Path) (v : V)
    (x y : ℝ) :
    |drift v * (evalW (T F) x v - evalW (T F) y v)| ≤ (1+L*‖T‖)*‖F‖*|x-y| := by
  let f (x) := evalW F x v - r x v * evalW (T F) x v
  have he : drift v * (evalW (T F) x v - evalW (T F) y v) = ∫ z in y..x, f z := by
    rcases lt_trichotomy x y with hl|rfl|hl
    · rw [intervalIntegral.integral_symm,← ht.balance h F _ hl]; ring
    · simp
    exact ht.balance h _ _ hl
  rw [he,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs]
  have hp := (evalW_bound (T F) t v).trans (T.le_opNorm F)
  have hm : |r t v| ≤ L := by rw [abs_of_pos (h.pos.trans_le (h.range _ _).1)]; exact (h.range _ _).2
  unfold f
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (evalW_bound _ _ _) (mul_le_mul hm hp (abs_nonneg _) ((abs_nonneg _).trans hm))).trans_eq
    (by ring)

end Shock
