import Shock.NormalFlux

/-! Find a point of bounded density just before each slice, at small
integrated density cost. Apply this first to the whole normal flux. -/
noncomputable section
open MeasureTheory Set Filter HardSpheres
namespace Shock

theorem density_point {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℝ} {F : Path}, Profile m F → SlabBudget m B →
      ∀ x : ℝ, ∃ a ≤ x, density (F a) ≤ D ∧ (∫ y in a..x, density (F y)) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := short_intervals B hB (half_pos hε)
  let δ := ε/(2*C)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : δ*(2*C) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨2*C,by positivity,?_⟩
  intro m F hf hb x
  have hx : x-δ ≤ x := by linarith
  have hi : Continuous (fun y => density (F y)) := continuous_density.comp F.continuous
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx) hi.continuousOn
  have hj := hi.intervalIntegrable (μ := volume) (x-δ) x
  have hu : (∫ y in x-δ..x, density (F y)) ≤ ε :=
    (hc hf hb hx).trans (by linarith only [hl])
  refine ⟨a,ha.2,?_,?_⟩
  · have ht := (intervalIntegral.integral_mono_on hx
      (continuous_const.intervalIntegrable _ _) hj (fun _ h => hm h)).trans hu
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at ht
    exact le_of_mul_le_mul_left (ht.trans_eq hl.symm) hd
  exact (intervalIntegral.integral_mono_interval ha.1 ha.2 le_rfl
    (Eventually.of_forall fun y => integral_nonneg (hf.nonneg y)) hj).trans hu

theorem uniform_normal_flux {B : ℝ} (hB : 1 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℝ} {F : Path}, Profile m F → SlabBudget m B →
      ∀ x, bulk 0 (F x) ≤ A := by
  have ho := Probe.odds_pos 1
  have hb : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨D,hD,hd⟩ := density_point hB (by positivity : 0 < 1/(96*Probe.odds 1))
  refine ⟨2*(D+5*B),by positivity,?_⟩
  intro m F hf hc x
  have hu := unsigned_cubic MeasurableSet.univ (by decide : 0 ≤ 3)
  obtain ⟨g,hg,_,hm⟩ := hf.toSigned.max_flux hu
  have hz : 0 ≤ bulk 0 g := bulk_nonneg (fun v => (hf.positive_ends _ hg v).le) _
  have hs (y) : bulk 0 (F y) ≤ bulk 0 g :=
    (le_abs_self _).trans ((hm y).trans_eq (abs_of_nonneg hz))
  have he (y) : bulk 0 (F y) ≤ D + 5*B + bulk 0 g / 2 := by
    obtain ⟨a,ha,hρ,hi⟩ := hd hf hc y
    have ht := hf.strip_growth hc.toBudget ha hs zero_lt_one MeasurableSet.univ
    have hw := mul_le_mul_of_nonneg_left hi (show 0 ≤ 48*Probe.odds 1*bulk 0 g by positivity)
    rw [show 48*Probe.odds 1*bulk 0 g*(1/(96*Probe.odds 1)) = bulk 0 g/2 by field_simp; ring] at hw
    change bulk 0 (F y) ≤ bulk 0 (F a) + _ + _ at ht
    linarith only [hw,ht,hρ,(hf.toSigned.fluxes a).bulk_pressure (hf.nonneg a),hc.pressure_le]
  have hh : bulk 0 g ≤ D + 5*B + bulk 0 g / 2 :=
    hf.toSigned.extend_le hg hu.flux_continuous he
  linarith only [hh,hs x]

end Shock
