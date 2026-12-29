import Shock.Frequency
import Shock.Recovery

/-! A cone bound only at high speed, after controlling the absolute first
moment. The velocity cutoff is fixed across the compactified trajectory. -/
noncomputable section
open MeasureTheory Set HardSpheres
namespace Shock

variable {g : Y} {F : Path} {m t B R C : ℝ}

theorem Fluxes.high_floor (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v)
    (hB : moment 1 g ≤ B) {v : V} (hv : 4*B ≤ ‖v‖) :
    density g * ‖v‖ / 2 ≤ frequency8 (phys g) v := by
  linarith only [(frequency_triangle hn v).1,hB,hv,
    mul_le_mul_of_nonneg_right (h.density_floor hn) (norm_nonneg v),norm_nonneg v]

def high (B : ℝ) := {v : V | 4*B ≤ ‖v‖}
lemma high_meas (B : ℝ) : MeasurableSet (high B) :=
  measurableSet_le measurable_const (by fun_prop)

theorem Profile.high_cone_mass (hf : Profile m F)
    (hB : ∀ x, moment 1 (F x) ≤ B) (hR : ∀ x, moment 4 (F x) ≤ R)
    (ht : 0 < t) (x : ℝ) :
    part (high B ∩ cone t) 4 (F x) ≤ 8*(24*R)*t := by
  have he (u) : high B ∩ cone u = band (high B) 1 u := by ext; simp [band,cone,wedge]
  rw [he]
  apply band_bound (high_meas B) (k := 3) (l := 1) (hf.nonneg _) le_rfl le_rfl ht
  intro u h₁ _ s hs hsub
  rw [← he] at hsub
  have h := cut_cubic hs (le_refl 3)
  obtain ⟨g,hg,hz,hm⟩ := hf.toSigned.max_flux h
  have hn (v) := (hf.positive_ends g hg v).le
  have hf' := hf.toSigned.slice_fluxes hg
  have hd := hf'.density_floor hn
  have hb := hf.toSigned.extend_le hg (continuous_moment 1 (by decide)) hB
  have hl := band_loss hs le_rfl hn (show 0 ≤ density g by linarith) h₁ (fun v hv => by
    have ha : |axial v| ≤ u*‖v‖ := (hsub hv).2
    have hh : 4*B ≤ ‖v‖ := (hsub hv).1
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ density g by linarith),
      mul_le_mul_of_nonneg_left (hf'.high_floor hn hb hh) h₁.le])
  have hg' := cone_gain hs (k := 3) (Or.inr rfl) hn h₁.le (hsub.trans inter_subset_right)
  have hb' := hf.toSigned.extend_le hg (continuous_moment 4 le_rfl) hR
  rw [h.change] at hz
  refine (hm x).trans (le_of_mul_le_mul_left ?_ (show 0 < density g by linarith))
  linarith only [hl,mul_le_mul_of_nonneg_left hg' h₁.le,congrArg (u * ·) hz,
    mul_le_mul_of_nonneg_left hb' (show 0 ≤ density g*u^2 from
      mul_nonneg (integral_nonneg hn) (sq_nonneg _))]

lemma split_high (hn : ∀ v, 0 ≤ phys g v) (B t : ℝ) :
    part (cone t) 4 g ≤ part (high B ∩ cone t) 4 g + (4*B)^4 * density g := by
  have hi := part_int (cone_meas t) (le_refl 4) g
  have hj := part_int ((high_meas B).inter (cone_meas t)) (le_refl 4) g
  have hk := (mass_integrable g).const_mul ((4*B)^4)
  rw [density,part,part,← integral_const_mul,← integral_add hj hk]
  apply integral_mono hi (hj.add hk)
  intro v
  simp only [Pi.add_apply,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hn v)
  by_cases h : 4*B ≤ ‖v‖
  · by_cases hc : v ∈ cone t <;> simp [cut,high,h,hc,show 0 ≤ (4*B)^4 by positivity]
  exact (cut_le _ _ _).trans ((pow_le_pow_left₀ (norm_nonneg v) (le_of_not_ge h) 4).trans
    (le_add_of_nonneg_left (cut_nn _ _ _)))

theorem Profile.recover_fourth (hf : Profile m F) (hR : ∀ x, density (F x) ≤ R)
    (hB : ∀ x, moment 1 (F x) ≤ B) (hu : ∀ x, bulk 3 (F x) ≤ C) (x : ℝ) :
    moment 4 (F x) ≤ 1024*C + 2*(4*B)^4*R := by
  have hc := continuous_moment 4 le_rfl
  obtain ⟨g,hg,hm⟩ := hf.toSigned.compact.exists_isMaxOn ⟨left m,mem_insert _ _⟩ hc.continuousOn
  have hb (y : ℝ) : moment 4 (F y) ≤ moment 4 g := hm (by simp)
  have hw (y : ℝ) : moment 4 (F y) ≤ 3/8 * moment 4 g + 512*C + (4*B)^4 * R := by
    have ho : 1/512*(moment 4 (F y) - part (cone (1/512)) 4 (F y)) ≤ bulk 3 (F y) :=
      off_cone (hf.nonneg y) (le_refl 3) _
    linarith only [hf.high_cone_mass hB hb (by norm_num : (0:ℝ) < 1/512) y,hu y,
      ho,split_high (hf.nonneg y) B (1/512),mul_le_mul_of_nonneg_left (hR y) (by positivity : 0 ≤ (4*B)^4)]
  have hr : 0 ≤ R := (integral_nonneg (hf.nonneg x)).trans (hR x)
  linarith only [hf.toSigned.extend_le hg hc hw,hb x,bulk_nonneg (hf.nonneg x) 3,hu x,
    mul_nonneg (by positivity : 0 ≤ (4*B)^4) hr]

end Shock
