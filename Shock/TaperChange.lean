import Shock.TaperPair
import Shock.Extrema

/-! The cubic test pays for the fourth moment of relative velocity. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock

def relFourth (g : Y) := ∫ p, tensorTest g (fun v w => ‖v-w‖^4) p

lemma fourth_triangle {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b+c) :
    a^4 ≤ 8*(b^4+c^4) := by
  have hx : a^2 ≤ 2*(b^2+c^2) := by
    linarith only [pow_le_pow_left₀ ha h 2,sq_nonneg (b-c)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hx 2,sq_nonneg (b^2-c^2)]

variable {m : ℝ} {g : Y}

lemma relFourth_integrable (hn : ∀ w, 0 ≤ phys g w) :
    Integrable (tensorTest g (fun v w => ‖v-w‖^4)) := by
  refine ((tensorTest.sum g (le_refl 4)).1.const_mul 8).mono' ?_ ?_
  · exact (show Continuous (tensorTest g (fun v w => ‖v-w‖^4)) by
      unfold tensorTest; fun_prop).aestronglyMeasurable
  filter_upwards [] with p
  simp only [tensorTest,Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hn _)) (hn _))]
  linarith only [mul_le_mul_of_nonneg_right (fourth_triangle (norm_nonneg _) (norm_sub_le p.1 p.2))
    (mul_nonneg (hn p.1) (hn p.2))]

theorem Fluxes.taper_change (h : Fluxes m g) (hn : ∀ w, 0 ≤ phys g w) :
    changeTest taper g + relFourth g / 4096 ≤ Taper.errorCoeff * (pressure m * moment 2 g) := by
  have hi : Integrable (fun v => axial v ^ 2 * phys g v) := by
    simpa only [sq] using normal_pressure_integrable g
  have hp : (∫ v, axial v ^ 2 * phys g v) = pressure m := by
    simpa only [sq] using h.normal
  obtain ⟨he,he'⟩ := tensorTest.prod g hi (moment_integrable 2 (by decide) g)
  obtain ⟨hf,hf'⟩ := tensorTest.swap g _ he
  obtain ⟨hd,hd'⟩ := taper_cubic.death g
  obtain ⟨hk,hk'⟩ := tensorTest.swap g _ hd
  obtain ⟨hg,hg'⟩ := (taper_cubic.gain g).2
  have hr := relFourth_integrable hn
  let D := tensorTest g (death taper)
  let D' := tensorTest g (flip (death taper))
  let E := tensorTest g (fun v w => axial v ^ 2 * ‖w‖^2)
  let E' := tensorTest g (flip (fun v w => axial v ^ 2 * ‖w‖^2))
  have ht : (∫ p, 2 * tensorTest g (birth taper) p +
      (1/2048) * tensorTest g (fun v w => ‖v-w‖^4) p) ≤
      ∫ p, (D p + D' p) + Taper.errorCoeff * (E p + E' p) := by
    apply integral_mono ((hg.const_mul _).add (hr.const_mul _))
      ((hd.add hk).add ((he.add hf).const_mul _))
    rintro ⟨v,w⟩
    simp only [Pi.add_apply,tensorTest,flip,death,norm_sub_rev w v]
    linarith only [mul_le_mul_of_nonneg_right (Taper.pair_bound v w) (mul_nonneg (hn v) (hn w))]
  have hd₂ : Integrable (fun p => D p + D' p) := hd.add hk
  have he₂ : Integrable (fun p => E p + E' p) := he.add hf
  rw [integral_add (hg.const_mul _) (hr.const_mul _),integral_add hd₂ (he₂.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at ht
  unfold D D' E E' at ht
  rw [integral_add hd hk,integral_add he hf,hk',hf',he',hp,← hd',← hg'] at ht
  rw [taper_cubic.change]
  unfold relFourth moment
  linarith only [ht]

theorem Profile.taper_derivative {F : Path} (hf : Profile m F) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun y => flux taper (F y)) d x ∧
      d + relFourth (F x) / 4096 ≤ Taper.errorCoeff * (pressure m * moment 2 (F x)) :=
  ⟨_,hf.toEquation.flux_deriv taper_cubic x,(hf.toSigned.fluxes x).taper_change (hf.nonneg x)⟩

end Shock
