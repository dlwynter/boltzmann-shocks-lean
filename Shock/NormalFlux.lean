import Shock.ShortIntervals

/-! Control of the absolute normal flux from entropy and the integrated
equation. The density has not yet been bounded pointwise. -/
noncomputable section
open MeasureTheory Set HardSpheres
open scoped ENNReal
namespace Shock
variable {m B a b Z : ℝ} {g : Y} {F : Path}

theorem bulk_zero_eq (g : Y) : bulk 0 g = ∫ v, |axial v| * phys g v := by
  simp [bulk,unsigned_eq,cut,radial]

theorem bulk_zero_int (g : Y) : Integrable (fun v => |axial v| * phys g v) := by
  simpa [unsigned,← mul_assoc,direction_eq,cut,radial] using
    (unsigned_cubic MeasurableSet.univ (by decide : 0 ≤ 3)).flux_integrable g

theorem Fluxes.bulk_pressure (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    bulk 0 g ≤ density g + pressure m := by
  rw [bulk_zero_eq,density,← h.normal,← integral_add (mass_integrable _) (normal_pressure_integrable _)]
  apply integral_mono (bulk_zero_int g) ((mass_integrable _).add (normal_pressure_integrable _))
  intro v
  simp only [Pi.add_apply]
  have ha : |axial v| ≤ 1 + axial v * axial v := by
    linarith only [sq_nonneg (|axial v|-1/2),sq_abs (axial v)]
  linarith only [mul_le_mul_of_nonneg_right ha (hn v)]

theorem normal_incoming (hn : ∀ v, 0 ≤ phys g v) :
    (∫ p, tensorTest g (normalProbe 0).loss p) ≤ 12 * (bulk 0 g * density g) := by
  have hm : Integrable (fun v => 1 * phys g v) := by simpa using mass_integrable g
  obtain ⟨hi,he⟩ := tensorTest.prod g (bulk_zero_int g) hm
  simp only [one_mul] at he
  rw [bulk_zero_eq,density,← he,← integral_const_mul]
  apply integral_mono ((normalProbe 0).reversed_eq g).1 (hi.const_mul _)
  rintro ⟨v,w⟩
  simp only [tensorTest,mul_one]
  linarith only [mul_le_mul_of_nonneg_right (normalProbe_zero_loss v w) (mul_nonneg (hn v) (hn w))]

variable {s : Set V} {T : ℝ}

theorem normal_created (hs : MeasurableSet s) (hn : ∀ v, 0 ≤ phys g v) :
    changeTest (unsigned s 0) g / 4 ≤ ∫ p, tensorTest g (normalProbe 0).gain p := by
  have hr := radial_cubic (by decide : 0 ≤ 3)
  have hc : gainTest (radial 0) g - lossTest (radial 0) g = 0 := by
    rw [← hr.change,show radial 0 = fun _ => 1 by ext; simp [radial]]
    exact invariant_mass.cancel g
  have he := unsigned_change hs (by decide : 0 ≤ 3) hn
  have hu : lossTest (radial 0) g ≤ 2 * ∫ p, tensorTest g (normalProbe 0).gain p := by
    obtain ⟨hi,hi'⟩ := hr.death g
    rw [hi',← integral_const_mul]
    apply integral_mono hi (((normalProbe 0).created_eq g).1.const_mul _)
    rintro ⟨v,w⟩
    have hx := normalProbe_gain 0 v w
    simp only [pow_zero,min_self,mul_one] at hx
    simp only [tensorTest,death,radial,pow_zero,one_mul]
    linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (hn v) (hn w))]
  linarith only [hc,he,hu,le_abs_self (changeTest (unsigned s 0) g)]

theorem normal_penalty (hg : Positive g) (hZ : bulk 0 g ≤ Z) (ht : 0 < T)
    (hs : MeasurableSet s) :
    ENNReal.ofReal (T/4 * changeTest (unsigned s 0) g -
      (12*T*Probe.odds T*Z)*density g) ≤ Shock.dissipation g := by
  have hn (v) := (hg v).le
  have hd : 0 ≤ density g := integral_nonneg hn
  apply le_trans _ ((normalProbe 0).penalty_pair hg ht)
  apply ENNReal.ofReal_le_ofReal
  have ho := Probe.odds_pos T
  linarith only [mul_le_mul_of_nonneg_left (normal_created hs hn) ht.le,
    mul_le_mul_of_nonneg_left (normal_incoming hn) (mul_pos ht ho).le,
    mul_le_mul_of_nonneg_right hZ (mul_nonneg (mul_pos ht ho).le hd)]

theorem Profile.strip_growth (hf : Profile m F) (hc : Budget m B) (hab : a ≤ b)
    (hZ : ∀ x, bulk 0 (F x) ≤ Z) (ht : 0 < T) (hs : MeasurableSet s) :
    flux (unsigned s 0) (F b) ≤ flux (unsigned s 0) (F a) + 4*B/T +
      48*Probe.odds T*Z*(∫ x in a..b, density (F x)) := by
  have hi : IntervalIntegrable (fun x => density (F x)) volume a b :=
    (continuous_density.comp F.continuous).intervalIntegrable a b
  have hu := unsigned_cubic hs (by decide : 0 ≤ 3)
  have hj := (hu.continuous_change F).intervalIntegrable (μ := volume) a b
  have he := hf.spend hc hab zero_le_one
    ((hj.const_mul (T/4)).sub (hi.const_mul (12*T*Probe.odds T*Z))) (fun x => by
      rw [ENNReal.ofReal_one,one_mul]
      exact normal_penalty (hf.positive x) (hZ x) ht hs)
  rw [intervalIntegral.integral_sub (hj.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hf.toEquation.change hu hab] at he
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul,add_mul,div_mul_cancel₀ _ ht.ne']
  linarith only [he]

end Shock
