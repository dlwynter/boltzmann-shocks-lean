import Shock.TaperFlux

/-! A flux extremum gives a good velocity center and hence a uniform
endpoint bound for all space intervals. -/
noncomputable section
open MeasureTheory Set HardSpheres
namespace Shock

variable {m : ℝ} {F : Path} {g : Y}

lemma Fluxes.exists_center (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v)
    (hz : changeTest taper g = 0) : ∃ v, around g v ≤ 8192*taperCost m + 1 := by
  by_contra! hu
  obtain ⟨hi,he⟩ := relFourth_eq hn
  have hd : (8192*taperCost m + 1)*density g ≤ relFourth g := by
    rw [density,← integral_const_mul,he]
    exact integral_mono ((mass_integrable g).const_mul _) hi
      (fun v => mul_le_mul_of_nonneg_right (hu v).le (hn v))
  linarith only [hd,h.taper_coercive hn,hz,h.density_floor hn]

def centerRadius (m : ℝ) := 1+8*pressure m*(8192*taperCost m + 1) + 32*pressure m^4

def fluxCost (m : ℝ) :=
  5000000*(8192*taperCost m + 1 + centerRadius m * pressure m) +
    3 * centerRadius m * heat m + centerRadius m * speed m

private lemma lower_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 4) :
    x^n ≤ 1+x^4 := by
  rcases le_total x 1 with h|h
  · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hn).trans (le_add_of_nonneg_left zero_le_one)

theorem Profile.taper_peak (hf : Profile m F) (x : ℝ) :
    |flux taper (F x)| ≤ fluxCost m := by
  obtain ⟨g,hg,hz,hm⟩ := hf.toSigned.max_flux taper_cubic
  have hn (v) := (hf.positive_ends _ hg v).le
  have h := hf.toSigned.slice_fluxes hg
  obtain ⟨v,hv⟩ := h.exists_center hn hz
  have hp := pressure_pos m
  have hs := zero_lt_one.trans_le (speed_lower m)
  have hh : 0 < heat m := by unfold heat; positivity
  have hu (n) (hk : n ≤ 4) : ‖v‖^n ≤ centerRadius m := by
    unfold centerRadius
    linarith only [lower_power (norm_nonneg v) n hk,h.center_fourth hn v,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ 8 * pressure m by positivity)]
  have h₁ : ‖v‖ ≤ centerRadius m := by simpa using hu 1 (by decide)
  have h₂ := mul_le_mul_of_nonneg_right (hu 2 (by decide)) hp.le
  have h₃ := mul_le_mul_of_nonneg_right (hu 3 (by decide)) hs.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ hh.le
  have hr := abs_le.mp (h.remainder_bound hn v)
  refine (hm x).trans ?_
  rw [abs_le,fluxCost]
  constructor <;> linarith only [h₂,h₃,h₄,hr.1,hr.2,hv,
    mul_nonneg (norm_nonneg v) hh.le,mul_nonneg (pow_nonneg (norm_nonneg v) 3) hs.le]

@[fun_prop] theorem continuous_taperCost : Continuous taperCost := by
  have hp : ∀ x, 8 * pressure x * 8192 ≠ 0 := fun x => by
    have := pressure_pos x
    positivity
  unfold taperCost
  apply Continuous.div _ _ hp <;> unfold pressure <;> fun_prop

@[fun_prop] theorem continuous_fluxCost : Continuous fluxCost := by
  unfold fluxCost centerRadius heat pressure
  fun_prop

end Shock
