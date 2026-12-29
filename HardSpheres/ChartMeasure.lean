import HardSpheres.GainMeasure

/-! Identification of the finite gain law with the actual Carleman chart,
including arbitrary measurable tests of both collision children. -/
noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
open OAI.BoltzmannNonuniqueness.CarlemanCoordinates
open scoped ENNReal

namespace HardSpheres

abbrev ChartParameters := V × (ℝ × ℝ)

def chartChildPair (v : V) (p : ChartParameters) : V × V :=
  (p.1, chart v p.1 p.2.1 p.2.2)

def chartDensity (g : V → ℝ) (v : V) (p : ChartParameters) : ℝ≥0∞ :=
  ((ENNReal.ofReal (2 * Real.pi))⁻¹ * 2) * ENNReal.ofReal (g p.1) *
    ENNReal.ofReal (‖normal v p.1‖⁻¹) * ENNReal.ofReal (g (chart v p.1 p.2.1 p.2.2))

def chartLaw (g : V → ℝ) (v : V) : Measure (V × V) :=
  Measure.map (chartChildPair v)
    (((volume : Measure V).prod ((volume : Measure ℝ).prod volume)).withDensity (chartDensity g v))

theorem measurable_chartChildPair (v : V) : Measurable (chartChildPair v) :=
  measurable_fst.prodMk (ChartKernel.measurable_point v)

theorem measurable_chartDensity {g : V → ℝ} (hm : Measurable g) (v : V) :
    Measurable (chartDensity g v) := by
  have hc := ChartKernel.measurable_point v
  have hn : Measurable (fun p : ChartParameters => ENNReal.ofReal (‖normal v p.1‖⁻¹)) := by
    unfold normal VelocityWeight.transverse
    fun_prop
  unfold chartDensity
  fun_prop

theorem chartLaw_lintegral {g : V → ℝ} (hm : Measurable g) (v : V)
    {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂chartLaw g v) =
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ * 2) * ∫⁻ p : V,
        ENNReal.ofReal (g p) * ENNReal.ofReal (‖normal v p‖⁻¹) *
          ∫⁻ α : ℝ, ∫⁻ β : ℝ, ENNReal.ofReal (g (chart v p α β)) * F (p, chart v p α β) := by
  rw [chartLaw, lintegral_map hF (measurable_chartChildPair v),
    lintegral_withDensity_eq_lintegral_mul _ (f := chartDensity g v)
      (g := fun p => F (chartChildPair v p)) (measurable_chartDensity hm v)
      (by exact hF.comp (measurable_chartChildPair v))]
  have hc := ChartKernel.measurable_point v
  have hn : Measurable (fun p : ChartParameters => ENNReal.ofReal (‖normal v p.1‖⁻¹)) := by
    unfold normal VelocityWeight.transverse
    fun_prop
  have htest : Measurable (fun p : ChartParameters =>
      ENNReal.ofReal (g (chart v p.1 p.2.1 p.2.2)) * F (chartChildPair v p)) := by
    exact (ENNReal.measurable_ofReal.comp (hm.comp hc)).mul
      (hF.comp (measurable_chartChildPair v))
  have hfull : Measurable (fun p : ChartParameters =>
      ENNReal.ofReal (g p.1) * ENNReal.ofReal (‖normal v p.1‖⁻¹) *
        (ENNReal.ofReal (g (chart v p.1 p.2.1 p.2.2)) * F (chartChildPair v p))) := by
    exact ((ENNReal.measurable_ofReal.comp (hm.comp measurable_fst)).mul hn).mul htest
  calc
    _ = ∫⁻ p : ChartParameters, ((ENNReal.ofReal (2 * Real.pi))⁻¹ * 2) *
        (ENNReal.ofReal (g p.1) * ENNReal.ofReal (‖normal v p.1‖⁻¹) *
          (ENNReal.ofReal (g (chart v p.1 p.2.1 p.2.2)) * F (chartChildPair v p))) := by
      apply lintegral_congr
      intro p
      simp only [Pi.mul_apply, chartDensity]
      ac_rfl
    _ = ((ENNReal.ofReal (2 * Real.pi))⁻¹ * 2) * ∫⁻ p : ChartParameters,
        ENNReal.ofReal (g p.1) * ENNReal.ofReal (‖normal v p.1‖⁻¹) *
          (ENNReal.ofReal (g (chart v p.1 p.2.1 p.2.2)) * F (chartChildPair v p)) :=
      lintegral_const_mul _ hfull
    _ = _ := by
      congr 1
      refine (lintegral_prod (μ := (volume : Measure V))
        (ν := (volume : Measure ℝ).prod volume) _ hfull.aemeasurable).trans ?_
      apply lintegral_congr
      intro p
      have ht : Measurable (fun ab : ℝ × ℝ =>
          ENNReal.ofReal (g (chart v p ab.1 ab.2)) * F (p, chart v p ab.1 ab.2)) :=
        by
          have hslice := htest.comp (measurable_prodMk_left (x := p) (β := ℝ × ℝ))
          exact hslice
      refine (lintegral_const_mul (μ := (volume : Measure ℝ).prod volume)
        (ENNReal.ofReal (g p) * ENNReal.ofReal (‖normal v p‖⁻¹)) ht).trans ?_
      congr 1
      exact lintegral_prod _ ht.aemeasurable

theorem chartLaw_tensor {g : V → ℝ} (hm : Measurable g) (v : V)
    {f h : V → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ q, f q.1 * h q.2 ∂chartLaw g v) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        chartGain (volume.withDensity (fun w => ENNReal.ofReal (g w) * f w))
          (fun w => ENNReal.ofReal (g w) * h w) v := by
  rw [chartLaw_lintegral hm v (F := fun q => f q.1 * h q.2) (by fun_prop),
    chartGain_eq_density_integral (f := fun w => ENNReal.ofReal (g w) * f w)
      (g := fun w => ENNReal.ofReal (g w) * h w) (by fun_prop) (by fun_prop)]
  rw [← mul_assoc]
  congr 1
  apply lintegral_congr
  intro p
  have ht : Measurable (fun ab : ℝ × ℝ =>
      ENNReal.ofReal (g (chart v p ab.1 ab.2)) * h (chart v p ab.1 ab.2)) := by
    have hc : Measurable (fun ab : ℝ × ℝ => chart v p ab.1 ab.2) := by
        have hslice := (ChartKernel.measurable_point v).comp (measurable_prodMk_left (x := p) (β := ℝ × ℝ))
        exact hslice
    exact (ENNReal.measurable_ofReal.comp (hm.comp hc)).mul (hh.comp hc)
  unfold chartProfile
  have hi : (∫⁻ α : ℝ, ∫⁻ β : ℝ,
      ENNReal.ofReal (g (chart v p α β)) * (f p * h (chart v p α β))) =
      f p * ∫⁻ α : ℝ, ∫⁻ β : ℝ,
        ENNReal.ofReal (g (chart v p α β)) * h (chart v p α β) := by
    calc
      _ = ∫⁻ α : ℝ, ∫⁻ β : ℝ, f p *
          (ENNReal.ofReal (g (chart v p α β)) * h (chart v p α β)) := by
        apply lintegral_congr
        intro α
        apply lintegral_congr
        intro β
        ac_rfl
      _ = ∫⁻ α : ℝ, f p * ∫⁻ β : ℝ,
          ENNReal.ofReal (g (chart v p α β)) * h (chart v p α β) := by
        apply lintegral_congr
        intro α
        have hs := ht.comp (measurable_prodMk_left (x := α) (β := ℝ))
        exact lintegral_const_mul (μ := volume) (f p) hs
      _ = _ := lintegral_const_mul (μ := volume) (f p) (ht.lintegral_prod_right' (ν := volume))
  rw [hi]
  ac_rfl

/-- The product formula determines the whole law, including nonrectangular regions. -/
theorem gainLaw_eq_chartLaw {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    gainLaw g v = chartLaw g v := by
  have := gainLaw_finite hM hm hg v
  apply Measure.ext_prod
  intro A B hA hB
  have hf : Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hA
  have hh : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hB
  rw [measure_prod_as_tensor _ hA hB, measure_prod_as_tensor _ hA hB,
    gainLaw_tensor hm (fun w => (hg w).1) v hf hh, chartLaw_tensor hm v hf hh,
    ← nonnegativeGain_eq_raw (by fun_prop) (by fun_prop),
    nonnegativeGain_eq_chartGain (by fun_prop) (by fun_prop)]

theorem gainLaw_le_twice_chartLaw {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) {A : Set (V × V)}
    (hA : MeasurableSet A) (hcover : ∀ q, q ∈ A ∨ q.swap ∈ A) :
    gainLaw g v univ ≤ 2 * chartLaw g v A := by
  calc
    _ ≤ gainLaw g v (A ∪ (Prod.swap ⁻¹' A)) :=
      measure_mono (fun q _ => hcover q)
    _ ≤ gainLaw g v A + gainLaw g v (Prod.swap ⁻¹' A) := measure_union_le _ _
    _ = _ := by rw [gainLaw_region_symm hM hm hg v hA, gainLaw_eq_chartLaw hM hm hg v, two_mul]

/-- The restricted plane integral with its graph Jacobian and the output weight. -/
def planeCost (g : V → ℝ) (v : V) (A : Set (V × V)) (p : V) : ℝ≥0∞ :=
  ENNReal.ofReal (‖normal v p‖⁻¹) *
    ∫⁻ ab : ℝ × ℝ, ENNReal.ofReal (g (chart v p ab.1 ab.2)) *
      A.indicator (fun _ => ENNReal.ofReal (W v)) (p, chart v p ab.1 ab.2)
        ∂((volume : Measure ℝ).prod volume)

theorem twice_chart_normalization :
    (2 : ℝ≥0∞) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ * 2) = ENNReal.ofReal (2 / Real.pi) := by
  rw [ENNReal.ofReal_div_of_pos Real.pi_pos, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.mul_inv (by left; norm_num) (by right; norm_num; exact Real.pi_pos), div_eq_mul_inv]
  calc
    _ = 2 * ((2 : ℝ≥0∞)⁻¹ * 2) * (ENNReal.ofReal Real.pi)⁻¹ := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

theorem twice_weighted_chartLaw {g : V → ℝ} (hm : Measurable g) (v : V)
    {A : Set (V × V)} (hA : MeasurableSet A) :
    ENNReal.ofReal (W v) * (2 * chartLaw g v A) =
    ∫⁻ p, ENNReal.ofReal (g p) * (ENNReal.ofReal (2 / Real.pi) * planeCost g v A p) := by
  have hi : Measurable (A.indicator (fun _ => ENNReal.ofReal (W v))) := measurable_const.indicator hA
  rw [mul_left_comm, ← lintegral_indicator_const hA, chartLaw_lintegral hm v hi,
    ← mul_assoc, twice_chart_normalization, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  have hc := (ChartKernel.measurable_point v).comp (measurable_prodMk_left (x := p) (β := ℝ × ℝ))
  have ht : Measurable (fun ab : ℝ × ℝ => ENNReal.ofReal (g (chart v p ab.1 ab.2)) *
      A.indicator (fun _ => ENNReal.ofReal (W v)) (p, chart v p ab.1 ab.2)) := by
    exact (ENNReal.measurable_ofReal.comp (hm.comp hc)).mul (hi.comp (measurable_const.prodMk hc))
  rw [planeCost, lintegral_prod _ ht.aemeasurable]
  ac_rfl

end HardSpheres
