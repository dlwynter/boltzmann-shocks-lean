import Shock.Lower

/-! A quantitative hard-sphere frequency floor. A split in input speed
replaces the fractional Hölder estimate in the notes. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open scoped RealInnerProductSpace
namespace Shock
variable {m : ℝ} {g : Y}

theorem Fluxes.shifted (h : Fluxes m g) (v : V) :
    Integrable (fun w => axial w * ‖v-w‖^2 * phys g w) ∧
    (∫ w, axial w * ‖v-w‖^2 * phys g w) = heat m - 2 * pressure m * axial v +
      speed m * ‖v‖^2 := by
  let H (i : Fin 3) (w : V) := v i * (axial w * w i * phys g w)
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (H i) :=
    ((invariant_coord i).toCubic.flux_integrable g).const_mul _
  have hj : Integrable (fun w => ∑ i, H i w) := integrable_finsetSum _ hi
  have he := invariant_energy.toCubic.flux_integrable g
  have hl : Integrable (fun w => axial w * ‖w‖ ^ 2 * phys g w - 2 * ∑ i, H i w) :=
    he.sub (hj.const_mul 2)
  have hs (w : V) : axial w * ‖v-w‖^2 * phys g w =
      axial w * ‖w‖^2 * phys g w - 2 * (∑ i, H i w) + ‖v‖^2 * (axial w * phys g w) := by
    rw [norm_sub_rev,norm_sub_sq_real,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial,H]
    simp_rw [← mul_assoc (v _) _ (phys g w),mul_left_comm (v _) (axial w)]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp_rw [hs]
  refine ⟨hl.add ((axial_integrable g).const_mul _),?_⟩
  rw [integral_add hl ((axial_integrable g).const_mul _),integral_sub he (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ hi,h.mass]
  have hc (i : Fin 3) : (∫ w, H i w) = v i * axis (pressure m) i := by
    unfold H
    rw [integral_const_mul]
    exact congrArg (v i * ·) (h.2.1 i)
  simp_rw [hc]
  have hk : (∫ w, axial w * ‖w‖^2 * phys g w) = heat m := h.2.2
  rw [hk]
  simp [axis,axial]
  ring

theorem Fluxes.obstruction (h : Fluxes m g) (v : V) :
    2 ≤ ∫ w, axial w * ‖v-w‖^2 * phys g w := by
  rw [(h.shifted v).2]
  have hj := speed_lower m
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hj)
  have ha : axial v ^ 2 ≤ ‖v‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_axial_le_norm v) 2
  unfold heat pressure
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (speed m)),
    sq_nonneg (speed m * axial v - (speed m ^ 2 + 1)),hj,sq_nonneg (speed m-1)]

theorem frequency_triangle (hn : ∀ w, 0 ≤ phys g w) (v : V) :
    ‖v‖ * density g - moment 1 g ≤ frequency8 (phys g) v ∧
    frequency8 (phys g) v ≤ ‖v‖ * density g + moment 1 g := by
  have hi := (mass_integrable g).const_mul ‖v‖
  have hj := moment_integrable 1 (by decide) g
  have hk := frequency_integrable g v
  unfold frequency8 density moment
  rw [← integral_const_mul,← integral_sub hi hj,← integral_add hi hj]
  constructor
  · apply integral_mono (hi.sub hj) hk
    intro w
    have h := norm_add_le (v-w) w
    rw [sub_add_cancel] at h
    simp only [Pi.sub_apply,pow_one,← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hn w)
  · apply integral_mono hk (hi.add hj)
    intro w
    simp only [Pi.add_apply,pow_one,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hn w)

private theorem split_cost {L : ℝ} (hL : 0 < L) {v : V} (hv : ‖v‖ ≤ L) (w : V) :
    axial w * ‖v-w‖ ^ 2 ≤ (2*L^2) * ‖v-w‖ + (4/L) * ‖w‖^4 := by
  have ha := (le_abs_self _).trans (abs_axial_le_norm w)
  have hd := norm_sub_le v w
  have hw := norm_nonneg w
  have ht := norm_nonneg (v-w)
  rcases le_total ‖w‖ L with h|h
  · have h₁ : ‖w‖ * ‖v-w‖ ≤ L * (2 * L) :=
      mul_le_mul h (by linarith) ht hL.le
    linarith only [mul_le_mul_of_nonneg_right h₁ ht,
      mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v-w‖),
      show 0 ≤ 4/L * ‖w‖^4 by positivity]
  · have h₁ := pow_le_pow_left₀ ht (show ‖v-w‖ ≤ 2 * ‖w‖ by linarith) 2
    have h₂ : ‖w‖ * (2*‖w‖)^2 ≤ (4/L) * ‖w‖^4 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hL]
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ‖w‖^3 by positivity)]
    exact (mul_le_mul ha h₁ (sq_nonneg _) hw).trans
      (h₂.trans (le_add_of_nonneg_left (by positivity)))

theorem Fluxes.frequency_lower (h : Fluxes m g) (hn : ∀ w, 0 ≤ phys g w)
    {B : ℝ} (hB : 0 < B) (h₁ : moment 1 g ≤ B) (h₄ : moment 4 g ≤ B) (v : V) :
    min (1/4) (1 / (2 * (8*B+4)^2 * (1+(8*B+4)))) * bracket v ≤ frequency8 (phys g) v := by
  let L := 8*B+4
  have hL : 0 < L := by unfold L; positivity
  have hr : bracket v ≤ 1 + ‖v‖ := Real.sqrt_le_iff.mpr
    ⟨by positivity,by unfold E; nlinarith [norm_nonneg v]⟩
  have hp := (one_le_bracket v).trans' zero_le_one
  rcases le_total L ‖v‖ with hv|hv
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans
      (le_trans ?_ (frequency_triangle hn v).1)
    have hx := mul_le_mul_of_nonneg_left (h.density_floor hn) (norm_nonneg v)
    unfold L at hv
    linarith
  have hi := frequency_integrable g v
  have hj := moment_integrable 4 le_rfl g
  have he : 2 ≤ (2*L^2) * frequency8 (phys g) v + (4/L) * moment 4 g := by
    rw [frequency8,moment,← integral_const_mul,← integral_const_mul,
      ← integral_add (hi.const_mul _) (hj.const_mul _)]
    refine (h.obstruction v).trans (integral_mono (h.shifted v).1
      ((hi.const_mul _).add (hj.const_mul _)) ?_)
    intro w
    dsimp only
    linarith only [mul_le_mul_of_nonneg_right (split_cost hL hv w) (hn w)]
  have hb : 4/L * moment 4 g ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    unfold L
    linarith
  have hh : 1 ≤ 2 * L^2 * frequency8 (phys g) v := by linarith
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans ?_
  change 1 / (2*L^2*(1+L)) * bracket v ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hr,hv,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+L)]

theorem frequency_bounds_of_moments {M : ℝ} (hm : UniformMoments M)
    (hd : NoColdConcentration M) : FrequencyBounds M := by
  obtain ⟨B,hB,h⟩ := hm
  obtain ⟨_,C,_,hC,hρ⟩ := hd
  refine ⟨min (1/4) (1 / (2 * (8*B+4)^2 * (1+(8*B+4)))), C+B, by positivity,
    by positivity,?_⟩
  intro m hM F hf x v
  have hi := h m hM F hf x
  refine ⟨(hf.toSigned.fluxes x).frequency_lower (hf.nonneg x) hB hi.1 hi.2 v,
    ((frequency_triangle (hf.nonneg x) v).2).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (hρ m hM F hf x).2 (norm_nonneg v),
    hi.1,mul_le_mul_of_nonneg_left (norm_le_bracket v) hC.le,
    mul_le_mul_of_nonneg_left (one_le_bracket v) hB.le]

end Shock
