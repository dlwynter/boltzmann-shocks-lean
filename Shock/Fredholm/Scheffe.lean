import Shock.Fredholm.Collision

/-! An L¹ criterion and a version allowing varying bounded tests on both sides. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Shock.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : ℕ → α → ℝ} {k : α → ℝ}

theorem scheffe (hi : ∀ n, Integrable (K n) μ) (hi' : Integrable k μ)
    (hp : ∀ n x, 0 ≤ K n x) (hp' : ∀ x, 0 ≤ k x)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => K n x) atTop (𝓝 (k x)))
    (hm : Tendsto (fun n => ∫ x, K n x ∂μ) atTop (𝓝 (∫ x, k x ∂μ))) :
    Tendsto (fun n => ∫ x, ‖K n x - k x‖ ∂μ) atTop (𝓝 0) := by
  have hs (n : ℕ) : Integrable (fun x => min (K n x) (k x)) μ := (hi n).inf hi'
  have hd : Tendsto (fun n => ∫ x, min (K n x) (k x) ∂μ) atTop (𝓝 (∫ x, k x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence k
      (fun n => (hs n).aestronglyMeasurable) hi'
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp n x) (hp' x))]
      exact min_le_right _ _
    filter_upwards [ha] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := k x))
  have he (n : ℕ) : (∫ x, ‖K n x - k x‖ ∂μ) =
      (∫ x, K n x ∂μ) + (∫ x, k x ∂μ) - 2 * (∫ x, min (K n x) (k x) ∂μ) := by
    rw [← integral_add (hi n) hi', ← integral_const_mul,
      ← integral_sub (show Integrable (fun x => K n x + k x) μ from (hi n).add hi') ((hs n).const_mul 2)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [Real.norm_eq_abs]
    rcases le_total (K n x) (k x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp only [he]
  simpa only [← two_mul,sub_self] using
    (hm.add (tendsto_const_nhds (x := ∫ x, k x ∂μ))).sub (hd.const_mul 2)

theorem moving_integral (hi : ∀ n, Integrable (K n) μ) (hi' : Integrable k μ)
    (hl : Tendsto (fun n => ∫ x, ‖K n x - k x‖ ∂μ) atTop (𝓝 0))
    {H G : ℕ → α → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (H n)) (hm' : ∀ n, Measurable (G n))
    (hb : ∀ n x, ‖H n x‖ ≤ C) (hb' : ∀ n x, ‖G n x‖ ≤ C)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => H n x - G n x) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, K n x * H n x ∂μ) - (∫ x, k x * G n x ∂μ)) atTop (𝓝 0) := by
  have hh (n : ℕ) := (hm n).aestronglyMeasurable (μ := μ)
  have hg (n : ℕ) := (hm' n).aestronglyMeasurable (μ := μ)
  have h₁ : Tendsto (fun n => ∫ x, (K n x - k x) * H n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => (∫ x, ‖K n x - k x‖ ∂μ) * C)
    · intro n
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (((hi n).sub hi').norm.mul_const C)
      exact Eventually.of_forall fun x => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _))
    simpa using hl.mul_const C
  have h₂ : Tendsto (fun n => ∫ x, k x * (H n x - G n x) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖k x‖ * (C + C))
      (fun n => hi'.aestronglyMeasurable.mul ((hh n).sub (hg n))) (hi'.norm.mul_const _)
    · exact fun n => Eventually.of_forall fun x => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb n x) (hb' n x)))
          (norm_nonneg _))
    filter_upwards [ha] with x hx
    simpa using hx.const_mul (k x)
  rw [← add_zero (0 : ℝ)]
  refine (h₁.add h₂).congr' (Eventually.of_forall fun n => ?_)
  simp only [sub_mul,mul_sub]
  have hu := hi'.mul_bdd (hh n) (Eventually.of_forall (hb n))
  rw [integral_sub ((hi n).mul_bdd (hh n) (Eventually.of_forall (hb n))) hu,
      integral_sub hu (hi'.mul_bdd (hg n) (Eventually.of_forall (hb' n))),sub_add_sub_cancel]

end Shock.Fredholm
