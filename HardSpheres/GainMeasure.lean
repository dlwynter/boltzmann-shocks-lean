import HardSpheres.CarlemanBridge

/-! A finite measure on the two collision children, symmetric on arbitrary
measurable regions. This supplies the region exchange needed by the gain split. -/
noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace HardSpheres

def childPair (v : V) (p : V × S) : V × V :=
  (scatterLeft v p.1 p.2, scatterRight v p.1 p.2)

theorem measurable_childPair (v : V) : Measurable (childPair v) := by
  unfold childPair scatterLeft scatterRight normalComponent
  fun_prop

def gainLaw (g : V → ℝ) (v : V) : Measure (V × V) :=
  Measure.map (childPair v) (pairVol.withDensity (fun p => ENNReal.ofReal (gainTerm g v p)))

theorem gainLaw_lintegral {g : V → ℝ} (hg : Measurable g) (v : V)
    {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂gainLaw g v) =
      ∫⁻ p, ENNReal.ofReal (gainTerm g v p) * F (childPair v p) ∂pairVol := by
  rw [gainLaw, lintegral_map hF (measurable_childPair v),
    lintegral_withDensity_eq_lintegral_mul pairVol
      (f := fun p => ENNReal.ofReal (gainTerm g v p))
      (g := fun p => F (childPair v p))
      (by exact ENNReal.measurable_ofReal.comp (measurable_gainTerm hg v))
      (by exact hF.comp (measurable_childPair v))]
  rfl

theorem gainLaw_univ {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    gainLaw g v univ = ENNReal.ofReal (∫ p, gainTerm g v p ∂pairVol) := by
  have h := gainLaw_lintegral hm v (F := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  exact h.trans (ofReal_integral_eq_lintegral_ofReal (integrable_gainTerm hM hm hg v)
    (Filter.Eventually.of_forall (gainTerm_nonneg (fun w => (hg w).1) v))).symm

theorem gainLaw_finite {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) : IsFiniteMeasure (gainLaw g v) := by
  constructor
  rw [gainLaw_univ hM hm hg v]
  exact ENNReal.ofReal_lt_top

theorem gainLaw_tensor {g : V → ℝ} (hm : Measurable g) (hg : ∀ w, 0 ≤ g w) (v : V)
    {f h : V → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ q, f q.1 * h q.2 ∂gainLaw g v) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        rawNonnegativeGain (fun w => ENNReal.ofReal (g w) * f w)
          (fun w => ENNReal.ofReal (g w) * h w) v := by
  rw [gainLaw_lintegral hm v (F := fun q => f q.1 * h q.2) (by fun_prop),
    rawGain_eq_lintegral (f := fun w => ENNReal.ofReal (g w) * f w)
      (g := fun w => ENNReal.ofReal (g w) * h w) (by fun_prop) (by fun_prop)]
  rw [← lintegral_const_mul _ (f := rawGainIntegrand
    (fun w => ENNReal.ofReal (g w) * f w) (fun w => ENNReal.ofReal (g w) * h w) v)
      (by apply rawGainIntegrand_measurable <;> fun_prop)]
  apply lintegral_congr
  intro p
  rw [gainTerm, ENNReal.ofReal_mul (mul_nonneg (rate_nonneg v p) (hg _)),
    ENNReal.ofReal_mul (rate_nonneg v p), rate,
    ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [rawGainIntegrand, childPair, div_eq_mul_inv]
  ac_rfl

theorem gainLaw_tensor_symm {g : V → ℝ} (hm : Measurable g) (hg : ∀ w, 0 ≤ g w) (v : V)
    {f h : V → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ q, f q.1 * h q.2 ∂gainLaw g v) = ∫⁻ q, h q.1 * f q.2 ∂gainLaw g v := by
  rw [gainLaw_tensor hm hg v hf hh, gainLaw_tensor hm hg v hh hf,
    rawNonnegativeGain_symm (by fun_prop) (by fun_prop)]

theorem measure_prod_as_tensor (μ : Measure (V × V)) {A B : Set V}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ (A ×ˢ B) = ∫⁻ q, A.indicator (fun _ => (1 : ℝ≥0∞)) q.1 *
      B.indicator (fun _ => (1 : ℝ≥0∞)) q.2 ∂μ := by
  rw [← lintegral_indicator_one (hA.prod hB)]
  apply lintegral_congr
  intro q
  by_cases ha : q.1 ∈ A <;> by_cases hb : q.2 ∈ B <;> simp [ha, hb]

theorem gainLaw_swap {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    Measure.map Prod.swap (gainLaw g v) = gainLaw g v := by
  have := gainLaw_finite hM hm hg v
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
    measure_prod_as_tensor _ hB hA, measure_prod_as_tensor _ hA hB]
  exact gainLaw_tensor_symm hm (fun w => (hg w).1) v
    (measurable_const.indicator hB) (measurable_const.indicator hA)

theorem gainLaw_region_symm {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V)
    {A : Set (V × V)} (hA : MeasurableSet A) :
    gainLaw g v (Prod.swap ⁻¹' A) = gainLaw g v A := by
  rw [← Measure.map_apply measurable_swap hA, gainLaw_swap hM hm hg v]

end HardSpheres
