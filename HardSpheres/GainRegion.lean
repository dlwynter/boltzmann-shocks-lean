import HardSpheres.SmallInput

/-! Orient the child pair by the larger of the distance and the scaled axial change.
The two alternatives give a thin strip or a disk charged to axial flux. -/
noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
namespace HardSpheres

def gainScale : ℝ := 64 * 256 ^ 8

theorem gainScale_ge : 2 ≤ gainScale := by norm_num [gainScale]
theorem gainScale_pos : 0 < gainScale := by linarith [gainScale_ge]

def axialDist (v p : V) := |axial p - axial v|

def gainScore (v p : V) := max ‖v - p‖ (gainScale * axialDist v p)

def gainRegion (v : V) : Set (V × V) :=
  {q | E q.1 ≤ (1 / 256 : ℝ) ^ 2 * E v ∨
    ((1 / 256 : ℝ) ^ 2 * E v ≤ E q.2 ∧ gainScore v q.2 ≤ gainScore v q.1)}

theorem measurableSet_gainRegion (v : V) : MeasurableSet (gainRegion v) := by
  have hs : Measurable (gainScore v) := by
    unfold gainScore axialDist axial
    fun_prop
  exact (measurableSet_le (measurable_E.comp measurable_fst) measurable_const).union
    ((measurableSet_le measurable_const (measurable_E.comp measurable_snd)).inter
      (measurableSet_le (hs.comp measurable_snd) (hs.comp measurable_fst)))

theorem gainRegion_cover (v : V) (q : V × V) :
    q ∈ gainRegion v ∨ q.swap ∈ gainRegion v := by
  simp only [gainRegion, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  rcases le_total (E q.1) ((1 / 256 : ℝ) ^ 2 * E v) with h₁|h₁
  · exact Or.inl (Or.inl h₁)
  rcases le_total (E q.2) ((1 / 256 : ℝ) ^ 2 * E v) with h₂|h₂
  · exact Or.inr (Or.inl h₂)
  rcases le_total (gainScore v q.2) (gainScore v q.1) with h|h
  · exact Or.inl (Or.inr ⟨h₂,h⟩)
  · exact Or.inr (Or.inr ⟨h₁,h⟩)

theorem axialDist_le (v p : V) : axialDist v p ≤ ‖v - p‖ := by
  rw [norm_sub_rev]
  exact abs_axial_le_norm (p - v)

theorem axialDist_chart (v p : V) (α β : ℝ) :
    axialDist v (chart v p α β) = |α| := by
  change |VelocityWeight.axial (chart v p α β) - VelocityWeight.axial v| = _
  rw [axial_chart, add_sub_cancel_left]

theorem transverse_lower (v p : V) (ht : gainScale * axialDist v p ≤ ‖v - p‖) :
    ‖v - p‖ ≤ 2 * ‖normal v p‖ := by
  have hsplit : ‖v - p‖ ^ 2 = ‖normal v p‖ ^ 2 + (axialDist v p) ^ 2 := by
    rw [axialDist, sq_abs, ← neg_sub (axial v) (axial p), neg_sq]
    exact VelocityWeight.norm_sq_split (v - p)
  have h0 : 0 ≤ axialDist v p := abs_nonneg _
  have h : 2 * axialDist v p ≤ ‖v - p‖ :=
    (mul_le_mul_of_nonneg_right gainScale_ge h0).trans ht
  nlinarith [norm_nonneg (normal v p)]

theorem large_input_weight_bound {M : ℝ} {g : V → ℝ}
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v ξ : V)
    (hξ : (1 / 256 : ℝ) ^ 2 * E v ≤ E ξ) :
    W v * g ξ ≤ M * 256 ^ 8 := by
  have hw : W v ≤ W ξ * 256 ^ 8 := by
    have he : E v ≤ E ξ * 256 ^ 2 := by linarith
    have h := pow_le_pow_left₀ (E_pos v).le he 4
    unfold W
    rw [mul_pow, ← pow_mul] at h
    exact h
  calc
    _ ≤ W ξ * 256 ^ 8 * g ξ := mul_le_mul_of_nonneg_right hw (hg ξ).1
    _ = W ξ * g ξ * 256 ^ 8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hg ξ).2 (by norm_num)

theorem chart_rectangle (v p : V) (α β : ℝ) (hn : normal v p ≠ 0)
    {R : ℝ} (hr : ‖chart v p α β - v‖ ≤ R) :
    ‖v - p‖ / ‖normal v p‖ * |α| ≤ R ∧ |β - tangentOrigin v p| ≤ R := by
  have h := chart_displacement_scaled v p α β hn
  have hr0 := (norm_nonneg _).trans hr
  have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
  constructor
  · have hsq : (‖v - p‖ / ‖normal v p‖ * |α|) ^ 2 ≤ R ^ 2 := by
      rw [mul_pow, sq_abs, ← mul_pow]
      nlinarith only [hs, h, sq_nonneg (β - tangentOrigin v p)]
    exact le_of_sq_le_sq hsq hr0
  · apply le_of_sq_le_sq _ hr0
    rw [sq_abs]
    nlinarith only [hs, h, sq_nonneg (‖v - p‖ / ‖normal v p‖ * α)]

theorem thin_rectangle (v p : V) (α β : ℝ) (hn : normal v p ≠ 0)
    (ht : gainScale * axialDist v p ≤ ‖v - p‖)
    (hs : gainScore v (chart v p α β) ≤ gainScore v p) :
    |α| ≤ ‖v - p‖ / gainScale ∧ |β - tangentOrigin v p| ≤ ‖v - p‖ := by
  rw [gainScore, gainScore, max_eq_left ht, max_le_iff, axialDist_chart, norm_sub_rev v] at hs
  exact ⟨(le_div_iff₀' gainScale_pos).mpr hs.2, (chart_rectangle v p α β hn hs.1).2⟩

theorem wide_rectangle (v p : V) (α β : ℝ) (hn : normal v p ≠ 0)
    (hs : gainScore v (chart v p α β) ≤ gainScore v p) :
    |α| ≤ ‖normal v p‖ * gainScale ∧
      |β - tangentOrigin v p| ≤ ‖v - p‖ * gainScale := by
  have hu : ‖chart v p α β - v‖ ≤ ‖v - p‖ * gainScale := by
    rw [norm_sub_rev]
    refine (le_max_left _ _).trans (hs.trans (max_le ?_ ?_))
    · exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [gainScale_ge])
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (axialDist_le v p) gainScale_pos.le
  obtain ⟨ha,hb⟩ := chart_rectangle v p α β hn hu
  refine ⟨?_,hb⟩
  have hd : 0 < ‖v - p‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hn
    rw [normal, h]
    rfl
  have hn' := norm_pos_iff.mpr hn
  field_simp at ha
  nlinarith only [ha, hd]

end HardSpheres
