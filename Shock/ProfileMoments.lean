import Shock.Peak
import Shock.First
import Shock.HighRecovery

/-! Uniform moment bounds on Mach slabs in the full velocity space. -/
noncomputable section
open MeasureTheory Set HardSpheres
namespace Shock

variable {m B R a b : ℝ} {g : Y} {F : Path}

def fourthRate (B R : ℝ) := (65536*B^2+32*B^4)*R
def fourthBudget (B R : ℝ) := fourthRate B R + 131072*B^2

theorem Fluxes.fourth_cost (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v)
    (hc : SlabBudget m B) (hr : density g ≤ R) :
    moment 4 g + 65536*B*changeTest taper g ≤ fourthRate B R := by
  have hb : 0 < B := zero_lt_one.trans_le hc.one
  have hd : 0 ≤ density g := integral_nonneg hn
  have hu : 0 ≤ relFourth g := integral_nonneg fun p =>
    mul_nonneg (mul_nonneg (by positivity) (hn p.1)) (hn p.2)
  have hp := pow_le_pow_left₀ (pressure_pos m).le hc.pressure_le 4
  have ht := (h.taper_coercive hn).trans (mul_le_mul_of_nonneg_right hc.cost hd)
  unfold fourthRate
  linarith only [h.fourth_relative hn,mul_le_mul_of_nonneg_right hp hd,
    mul_le_mul_of_nonneg_right hc.pressure_le hu,mul_le_mul_of_nonneg_left ht hb.le,
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 65536*B^2+32*B^4)]

theorem Profile.average_fourth (hf : Profile m F) (hc : SlabBudget m B)
    (hr : ∀ x, density (F x) ≤ R) (hab : a ≤ b) (hl : b-a ≤ 1) :
    (∫ x in a..b, moment 4 (F x)) ≤ fourthBudget B R := by
  have hi : IntervalIntegrable (fun x => moment 4 (F x)) volume a b :=
    ((continuous_moment 4 le_rfl).comp F.continuous).intervalIntegrable a b
  have hj := (taper_cubic.continuous_change F).intervalIntegrable (μ := volume) a b
  have hu := intervalIntegral.integral_mono_on hab (hi.add (hj.const_mul (65536*B)))
    (continuous_const.intervalIntegrable _ _) (fun x _ =>
      (hf.toSigned.fluxes x).fourth_cost (hf.nonneg x) hc (hr x))
  rw [intervalIntegral.integral_add hi (hj.const_mul _),intervalIntegral.integral_const_mul,
    hf.toEquation.change taper_cubic hab,intervalIntegral.integral_const,smul_eq_mul] at hu
  have hb : 0 < B := zero_lt_one.trans_le hc.one
  have hR : 0 ≤ R := (integral_nonneg (hf.nonneg a)).trans (hr a)
  have hd : 0 ≤ fourthRate B R := by unfold fourthRate; positivity
  have ha := abs_le.mp ((hf.taper_peak a).trans hc.endpoint)
  have hb' := abs_le.mp ((hf.taper_peak b).trans hc.endpoint)
  unfold fourthBudget
  linarith only [hu,mul_le_mul_of_nonneg_right hl hd,
    mul_le_mul_of_nonneg_left ha.2 hb.le,mul_le_mul_of_nonneg_left hb'.1 hb.le]

theorem Profile.fourth_flux (hf : Profile m F) (hc : SlabBudget m B)
    (hr : ∀ x, density (F x) ≤ R) (x : ℝ) :
    bulk 3 (F x) ≤ (1+16*R)*fourthBudget B R := by
  have hi : Continuous (fun t => moment 4 (F t)) :=
    (continuous_moment 4 le_rfl).comp F.continuous
  have hx : x-1 ≤ x := by linarith
  obtain ⟨y,⟨hy,hy'⟩,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx) hi.continuousOn
  have hz := (intervalIntegral.integral_mono_on hx
    (continuous_const.intervalIntegrable _ _) (hi.intervalIntegrable _ _) (fun _ h => hm h)).trans
    (hf.average_fourth hc hr hx (by linarith))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,one_mul] at hz
  have hu := unsigned_cubic MeasurableSet.univ (le_refl 3)
  have hj := (hu.continuous_change F).abs.intervalIntegrable (μ := volume) y x
  have hR : 0 ≤ R := (integral_nonneg (hf.nonneg x)).trans (hr x)
  have ht (z) (_ : z ∈ Icc y x) :
      |changeTest (unsigned univ 3) (F z)| ≤ 16*R * moment 4 (F z) := by
    have h₄ : 0 ≤ moment 4 (F z) :=
      integral_nonneg fun v => mul_nonneg (by positivity) (hf.nonneg z v)
    refine (crude_change MeasurableSet.univ (Or.inr rfl) (hf.nonneg z)).trans ?_
    change 16*(density (F z)*moment 4 (F z)) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (hr z) h₄]
  have he := (intervalIntegral.abs_integral_le_integral_abs hy').trans
    (intervalIntegral.integral_mono_on hy' hj ((hi.intervalIntegrable _ _).const_mul (16*R)) ht)
  rw [hf.toEquation.change hu hy',intervalIntegral.integral_const_mul] at he
  change |bulk 3 (F x) - bulk 3 (F y)| ≤ _ at he
  linarith only [(abs_le.mp he).2,hz,mul_le_mul_of_nonneg_left
    (hf.average_fourth hc hr hy' (by linarith)) hR,
    show bulk 3 (F y) ≤ moment 4 (F y) from bulk_le le_rfl (hf.nonneg y)]

theorem uniform_moments (M : ℝ) : UniformMoments M := by
  obtain ⟨B,hB,hb⟩ := slabBudget_exists M
  obtain ⟨R,hR,hr⟩ := uniform_density hB
  let C := (1+16*R)*fourthBudget B R
  let A := C + R + 192*R^2
  let D := 1024*C + 2*(4*A)^4*R
  have hC : 0 < C := by unfold C fourthBudget fourthRate; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max A D,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro m hm F hf x
  have hρ := hr hf (hb m hm)
  have hu (y) : bulk 3 (F y) ≤ C := hf.fourth_flux (hb m hm) hρ y
  have ha (y) : moment 1 (F y) ≤ A := by
    unfold A
    linarith only [hf.first_of_bulk_three hρ y,hu y]
  exact ⟨(ha x).trans (le_max_left _ _),
    (hf.recover_fourth hρ ha hu x).trans (le_max_right _ _)⟩

theorem frequency_bounds (M : ℝ) : FrequencyBounds M :=
  frequency_bounds_of_moments (uniform_moments M) (no_cold_concentration M)

end Shock
