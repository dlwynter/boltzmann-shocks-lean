import Shock.Neumann

/-! Realize weighted scalar fields as bounded continuous paths.
The velocity tail condition is local in the base variable. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

open scoped ZeroAtInfty

def evalW (F : Path) (x : ℝ) (v : V) := (F x).val v

@[fun_prop] theorem continuous_evalW (F : Path) :
    Continuous (fun p : ℝ × V => evalW F p.1 p.2) :=
  continuous_weighted.comp ((F.continuous.comp continuous_fst).prodMk continuous_snd)

theorem evalW_bound (F : Path) (x v) : |evalW F x v| ≤ ‖F‖ :=
  (coord_le _ _).trans (F.norm_coe_le_norm x)

theorem norm_of_coord {g : Y} {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, |g.val v| ≤ B) : ‖g‖ ≤ B := by
  change ‖g.val.toBCF‖ ≤ B
  exact (BoundedContinuousFunction.norm_le hB).mpr fun v => by rw [Real.norm_eq_abs]; exact h v

theorem path_bound {F : Path} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x v, |evalW F x v| ≤ B) : ‖F‖ ≤ B :=
  (BoundedContinuousFunction.norm_le hB).mpr fun x => norm_of_coord hB (h x)

theorem path_ext {F G : Path} (he : ∀ x v, evalW F x v = evalW G x v) : F = G := by
  ext x
  exact (ZeroAtInftyContinuousMap.ext (he x))

theorem evalW_lin (F G : Path) (s t x : ℝ) (v : V) :
    evalW (s • F + t • G) x v = s*evalW F x v + t*evalW G x v := rfl

theorem evalW_sub (F G : Path) (x v) :
    evalW (F-G) x v = evalW F x v - evalW G x v := rfl

theorem evalW_add (F G : Path) (x v) :
    evalW (F+G) x v = evalW F x v + evalW G x v := rfl

theorem tail_compact {ι : Type} {L : Filter ι} {v : ι → V} {x : ι → ℝ}
    (F : Path) (hv : Tendsto v L (cocompact V)) {K : Set ℝ} (hk : IsCompact K)
    (hx : ∀ᶠ i in L, x i ∈ K) : Tendsto (fun i => evalW F (x i) (v i)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,_,hr⟩ := uniform_tails (hk.image F.continuous) (half_pos he)
  filter_upwards [hx,(tendsto_E.comp hv).eventually (eventually_ge_atTop R)] with i hi h
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (hr _ (mem_image_of_mem _ hi) _ h).trans_lt (half_lt_self he)

def Decays (K : ℝ → V → ℝ) :=
  ∀ x, Tendsto (Function.uncurry K) (𝓝 x ×ˢ cocompact V) (𝓝 0)

theorem evalW_decays (F : Path) : Decays (evalW F) := fun x =>
  tail_compact F tendsto_snd (isCompact_closedBall x 1)
    (tendsto_fst.eventually (Metric.closedBall_mem_nhds x one_pos))

structure Field (K : ℝ → V → ℝ) : Prop where
  cont : Continuous (Function.uncurry K)
  tail : Decays K

theorem continuous_path {G : ℝ → Y}
    (hc : Continuous (fun p : ℝ × V => (G p.1).val p.2))
    (ht : Decays (fun x v => (G x).val v)) : Continuous G := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.continuousAt_iff'.mpr fun ε he => ?_
  have hp : 0 < ε/4 := by positivity
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp (ht x) _ hp)
  obtain ⟨r,hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0:V)).mp hQ
  have hl : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.closedBall (0:V) r,
      |(G y).val v - (G x).val v| < ε/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro v _
    have h₁ := hc.tendsto (x,v)
    have h₂ := (map_continuous (G x).val).continuousAt.tendsto.comp
      (continuous_snd.tendsto (x,v))
    exact (h₁.sub h₂).abs.eventually (gt_mem_nhds (by
      change |(G x).val v - (G x).val v| < ε/2; simpa using half_pos he))
  filter_upwards [hl,hP] with y hy hpy
  refine (dist_le_coord (half_pos he).le (fun v => ?_)).trans_lt (half_lt_self he)
  by_cases hv : v ∈ Metric.closedBall (0:V) r
  · exact (hy v hv).le
  have hq : Q v := hr hv
  have h₁ := h hpy hq
  have h₂ := h (mem_of_mem_nhds hP) hq
  simp only [Function.uncurry_apply_pair,dist_zero_right,Real.norm_eq_abs] at h₁ h₂
  exact (abs_sub _ _).trans (by linarith)

def assemble {K : ℝ → V → ℝ} (h : Field K) {B : ℝ} (hb : 0 ≤ B) (hu : ∀ x v, |K x v| ≤ B) :
    Path := by
  let G (x : ℝ) : Y :=
     { toFun := K x
       continuous_toFun := h.cont.comp (continuous_const.prodMk continuous_id)
       zero_at_infty' := (h.tail x).comp (tendsto_const_nhds.prodMk tendsto_id) }
  have hg (x) : ‖G x‖ ≤ B := norm_of_coord hb (hu x)
  exact BoundedContinuousFunction.mkOfBound ⟨G,continuous_path h.cont h.tail⟩ (B+B)
    (fun x y => by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _)))

theorem build_op {K : Path → ℝ → V → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ f, Field (K f)) (hb : ∀ f x v, |K f x v| ≤ C*‖f‖)
    (hl : ∀ (s t : ℝ) (f g : Path) x v,
      K (s • f + t • g) x v = s*K f x v + t*K g x v) :
    ∃ A : Op, ‖A‖ ≤ C ∧ ∀ f x v, evalW (A f) x v = K f x v := by
  let a (f) := assemble (hf f) (mul_nonneg hc (norm_nonneg _)) (hb f)
  have he (f x v) : evalW (a f) x v = K f x v := rfl
  let L : Path →ₗ[ℝ] Path := {
    toFun := a
    map_add' := fun f g => path_ext fun x v => by
      rw [evalW_add,he,he,he]; simpa using hl 1 1 f g x v
    map_smul' := fun s f => path_ext fun x v => by
      change K (s • f) x v = s * K f x v
      simpa using hl s 0 f f x v }
  have hu (f) : ‖L f‖ ≤ C * ‖f‖ := path_bound (by positivity) (hb f)
  exact ⟨L.mkContinuous C hu,ContinuousLinearMap.opNorm_le_bound _ hc hu,he⟩
end Shock
