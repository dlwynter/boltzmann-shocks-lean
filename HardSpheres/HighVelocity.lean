import HardSpheres.Quadratic

/-! The positive linear comparison operator is strictly below the loss
frequency at large velocity in the polynomial norm. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HardSpheres

theorem linear_gain_split {M δ : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) (hδ : 0 ≤ δ)
    (ht : ∀ w, w ∉ lowSet v → W w * g w ≤ δ) :
    W v * (∫ p, linearGainTerm g eighthProfile v p ∂pairVol) ≤
      15/16 * frequency8 g v + 2 * δ * (1 + gainFluxConstant) * frequency8 eighthProfile v := by
  let h := (lowSet v)ᶜ.indicator g
  have hn : Measurable h := hm.indicator (measurableSet_lowSet v).compl
  have hh (w : V) : W w * |h w| ≤ δ := by
    by_cases hx : w ∈ (lowSet v)ᶜ
    · rw [show h w = g w from indicator_of_mem hx _,abs_of_nonneg (hg w).1]
      exact ht w hx
    rw [show h w = 0 from indicator_of_notMem hx _,abs_zero,mul_zero]
    exact hδ
  have he (w : V) : (lowSet v).indicator g w + h w = g w := by
    by_cases hx : w ∈ lowSet v <;> simp [h,indicator,hx]
  have hd (p : V × S) : linearGainTerm g eighthProfile v p =
      restrictedGain (lowPair v) (splice8 g v) v p + linearGainTerm h eighthProfile v p := by
    rw [← linear_low_eq]
    unfold linearGainTerm
    linear_combination -rate v p * eighthProfile (childPair v p).2 * he (childPair v p).1 -
      rate v p * eighthProfile (childPair v p).1 * he (childPair v p).2
  have hi := (integrable_gainTerm (zero_le_one.trans (le_max_right M 1))
    (measurable_splice8 hm v) (splice8_bound hg v) v).indicator
    (measurable_childPair v (measurableSet_lowPair v))
  have hj := integrable_linearGainTerm hn eighthProfile_measurable hh
    (abs_velocity_bound eighthProfile_bound) v
  have hk := integrable_gainTerm zero_le_one eighthProfile_measurable eighthProfile_bound v
  have hx : (∫ p, linearGainTerm h eighthProfile v p ∂pairVol) ≤ 2*δ * GainV eighthProfile v := by
    rw [GainV,← integral_const_mul]
    apply integral_mono hj (hk.const_mul _)
    intro p
    have h₁ := mixed_term_bound hh (abs_velocity_bound eighthProfile_bound) v p
    rw [mul_one] at h₁
    exact (le_abs_self _).trans h₁
  have hi' : Integrable (restrictedGain (lowPair v) (splice8 g v) v) pairVol := hi
  have h₁ := full_gain_frequency zero_le_one eighthProfile_measurable eighthProfile_bound v
  simp_rw [hd]
  rw [integral_add hi' hj,mul_add]
  refine add_le_add (sharp_low_gain hm hg v) ?_
  linarith only [mul_le_mul_of_nonneg_left hx (W_pos v).le,
    mul_le_mul_of_nonneg_left h₁ hδ]

theorem positiveLinear_local {M δ : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) (hδ : 0 ≤ δ)
    (ht : ∀ w, (1/256:ℝ)^2 * E v ≤ E w → W w * g w ≤ δ) :
    W v * positiveLinear g eighthProfile v ≤
      15/16 * frequency8 g v + (3 + 2 * gainFluxConstant) * δ * frequency8 eighthProfile v := by
  have h₁ := linear_gain_split hm hg v hδ (fun w hw => ht w (le_of_not_ge hw))
  have h₂ := ht v (by linarith [E_pos v])
  have h₃ := frequency8_nonneg (fun w => (eighthProfile_bound w).1) v
  unfold positiveLinear
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ h₃]

theorem eighth_frequency_comparison {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, frequency8 eighthProfile v ≤ C * frequency8 (maxwell8 A b u) v := by
  obtain ⟨C,hC,h⟩ := frequency_comparison hA hb u
  refine ⟨C,hC,?_⟩
  intro v
  simpa using h eighthProfile_measurable eighthProfile_bound zero_le_one
    (sixth_le_eighth eighthProfile_bound) v

theorem high_velocity_gap {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ R : ℝ, 0 < R ∧ ∀ v, R ≤ E v →
      W v * positiveLinear (maxwell8 A b u) eighthProfile v ≤
        31/32 * frequency8 (maxwell8 A b u) v := by
  obtain ⟨C,hC,hν⟩ := eighth_frequency_comparison hA hb u
  obtain ⟨_,_,hg⟩ := maxwell8_bound hA.le hb u
  have hc := gainFluxConstant_pos
  obtain ⟨δ,hδ,hs⟩ := exists_pos_mul_lt (show (0:ℝ) < 1/32 by norm_num)
    ((3+2*gainFluxConstant)*C)
  obtain ⟨R,hR,ht⟩ := maxwell8_tail hA.le hb u hδ
  refine ⟨256^2*R,by positivity,?_⟩
  intro v hv
  refine (positiveLinear_local (maxwell8_continuous A b u).measurable hg v hδ.le
    (fun w hw => ht w (by linarith))).trans ?_
  have hp := frequency8_nonneg (fun w => (hg w).1) v
  linarith only [mul_le_mul_of_nonneg_left (hν v)
    (by positivity : 0 ≤ (3+2*gainFluxConstant)*δ),mul_le_mul_of_nonneg_right hs.le hp]

end HardSpheres
