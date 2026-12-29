import Shock.Fredholm.Invariants
import Shock.Spaces
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The equality case of entropy dissipation in the full velocity space.
The product identity makes sense on the zero set. We prove strict positivity
before passing to logarithms. -/

noncomputable section
open HardSpheres
open OAI.BoltzmannNonuniqueness (scatterLeft scatterRight)
open scoped RealInnerProductSpace
namespace Shock

def DetailedBalance (f : V → ℝ) : Prop :=
  ∀ v w (n : S), f (scatterLeft v w n) * f (scatterRight v w n) = f v * f w

/-- Split the relative velocity orthogonally into two equal lengths. -/
private lemma perpendicular {y : V} (hy : y ≠ 0) :
    ∃ u : V, ‖u‖ = ‖y‖ ∧ ⟪y,u⟫ = 0 := by
  obtain ⟨w,hw,ho⟩ := orthogonal8 (u := (direction8 y hy).val)
    (mem_sphere_zero_iff_norm.mp (direction8 y hy).property)
  change ⟪‖y‖⁻¹ • y,w⟫ = 0 at ho
  rw [real_inner_smul_left] at ho
  have h := (mul_eq_zero.mp ho).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  exact ⟨‖y‖ • w, by rw [norm_smul_of_nonneg (norm_nonneg _),hw,mul_one],
    by rw [real_inner_smul_right,h,mul_zero]⟩

/-- A zero nearest to a positive point would scatter with that point into
two velocities strictly nearer to it, both of them positive. -/
theorem DetailedBalance.positive {f : V → ℝ} (hb : DetailedBalance f)
    (hc : Continuous f) (hn : ∀ v, 0 ≤ f v) {z : V} (hz : 0 < f z) :
    ∀ v, 0 < f v := by
  intro p
  by_contra! hp
  let K := {v : V | f v = 0}
  have hK : IsClosed K := isClosed_eq hc continuous_const
  obtain ⟨v,hv,hd⟩ := hK.exists_infDist_eq_dist ⟨p,le_antisymm hp (hn p)⟩ z
  change f v = 0 at hv
  have hvz : v ≠ z := by rintro rfl; exact hz.ne' hv
  have hnear (w : V) (h : ‖w-z‖^2 < ‖v-z‖^2) : 0 < f w := by
    apply (hn w).lt_of_ne
    intro he
    have hh := hd.symm.trans_le (Metric.infDist_le_dist_of_mem (show w ∈ K from he.symm))
    rw [dist_comm z v,dist_comm z w,dist_eq_norm,dist_eq_norm] at hh
    exact h.not_ge (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  let y := (2:ℝ)⁻¹ • (v-z)
  have hy : y ≠ 0 := smul_ne_zero (by norm_num : (2:ℝ)⁻¹ ≠ 0) (sub_ne_zero.mpr hvz)
  have hy2 : 0 < ‖y‖^2 := pow_pos (norm_pos_iff.mpr hy) _
  obtain ⟨u,hu,ho⟩ := perpendicular hy
  have hne : y ≠ u := by
    intro he
    rw [← he,real_inner_self_eq_norm_sq] at ho
    exact hy2.ne' ho
  have hl : z+y+y = v := by unfold y; module
  have hr : z+y-y = z := add_sub_cancel_right _ _
  have hlen : ‖v-z‖^2 = 4*‖y‖^2 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    ring
  have h₁ : 0 < f (z+y+u) := hnear _ (by
    rw [hlen,show z+y+u-z = y+u by abel,norm_add_sq_real,hu,ho]
    linarith)
  have h₂ : 0 < f (z+y-u) := hnear _ (by
    rw [hlen,show z+y-u-z = y-u by abel,norm_sub_sq_real,hu,ho]
    linarith)
  obtain ⟨n,_,h₃,h₄⟩ := Fredholm.redistribute (z+y) y u hu.symm hne
  have bad := hb (z+y+y) (z+y-y) n
  rw [h₃,h₄,hl,hr,hv,zero_mul] at bad
  exact (mul_pos h₁ h₂).ne' bad

/-- The linear term has three free coefficients. Comparing opposite
velocities excludes a nonnegative quadratic coefficient. -/
theorem DetailedBalance.log_form {g : Y} (hb : DetailedBalance (phys g))
    (hp : ∀ v, 0 < phys g v) :
    ∃ (a : ℝ) (b : V) (c : ℝ), c < 0 ∧ ∀ v, Real.log (phys g v) =
      a + ⟪b,v⟫ + c * ‖v‖^2 := by
  let L := fun v => Real.log (phys g v)
  have hc : Continuous L := (phys_continuous g).log fun v => (hp v).ne'
  have hi : Fredholm.Invariant L := by
    intro v w n
    unfold L
    rw [← Real.log_mul (hp _).ne' (hp _).ne',hb v w n,Real.log_mul (hp _).ne' (hp _).ne']
  obtain ⟨⟨a,u,c,p,q⟩,h⟩ := Fredholm.invariant_polynomial L hc hi
  let b := u • Fredholm.normal + p • axis8 0 + q • axis8 1
  have he (v : V) : L v = a + ⟪b,v⟫ + c * ‖v‖^2 := by
    rw [h]
    simp only [b,inner_add_left,real_inner_smul_left,Fredholm.inner_normal,axis8_inner,
      Fredholm.polynomial]
    ring
  refine ⟨a,b,c,?_,he⟩
  by_contra! h0
  let t := ‖g‖ / Real.exp a + 1
  let v := t • axis8 0
  have hex : ∃ w, ‖w‖ = ‖v‖ ∧ a ≤ L w := by
    rcases le_total 0 ⟪b,v⟫ with h'|h'
    · refine ⟨v,rfl,?_⟩
      rw [he]
      linarith only [h',mul_nonneg h0 (sq_nonneg ‖v‖)]
    refine ⟨-v,norm_neg _,?_⟩
    rw [he,inner_neg_right,norm_neg]
    linarith only [h',mul_nonneg h0 (sq_nonneg ‖v‖)]
  obtain ⟨w,hw,hl⟩ := hex
  have ha : Real.exp a ≤ phys g w := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (hp w))
  have ht : t ≤ W w := by
    have hv : t ≤ ‖w‖ := by
      rw [hw,show ‖v‖ = |t| by simp [v,norm_smul,axis8_norm]]
      exact le_abs_self _
    exact hv.trans ((norm_le_E _).trans (by
      simpa only [W,pow_one] using pow_le_pow_right₀ (one_le_E w) (by norm_num : 1 ≤ (4:ℕ))))
  have hh := (mul_le_mul ht ha (Real.exp_pos _).le (W_pos _).le).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (W_pos _).le).trans (phys_bound g w))
  unfold t at hh
  rw [add_mul,div_mul_cancel₀ _ (Real.exp_pos _).ne',one_mul] at hh
  linarith [Real.exp_pos a]

end Shock
