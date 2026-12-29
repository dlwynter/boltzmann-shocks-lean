import Shock.RelativeEvents
import Shock.Centered

/-! Two tests detect production with large relative speed. The pressure
term in the incoming estimate contains no tangential moment. -/
noncomputable section
open HardSpheres MeasureTheory Set
namespace Shock

variable {m L : ℝ} {g : Y}

lemma signed_heat_bound {P : ℝ} (hp : 0 < P) (hL : 1 ≤ L) (v w : V) :
    axial w * ‖v-w‖^2 ≤
      (1/P) * (axial w * axial w) + 2*P*L^3 * (normalProbe 3).gain v w +
        (1/L) * (2*‖v-w‖^4 + (axial v * axial v)*(axial w * axial w)) := by
  let r := ‖v-w‖
  have hr : 0 ≤ r := norm_nonneg _
  have hx := normalProbe_gain 3 v w
  have hg : 0 ≤ (normalProbe 3).gain v w := (by positivity : 0 ≤ r * min (r^3) 1 / 2).trans hx
  have hl : 0 < L := by linarith
  rcases le_total r L with h|h
  · have hb : r^4 ≤ 2*L^3 * (normalProbe 3).gain v w := by
      have he : r^3 ≤ L^3 * min (r^3) 1 := by
        rcases le_total (r^3) 1 with h₃|h₃
        · rw [min_eq_left h₃]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)
        rw [min_eq_right h₃,mul_one]
        exact pow_le_pow_left₀ hr h 3
      unfold r at *
      linarith only [mul_le_mul_of_nonneg_left he hr,
        mul_le_mul_of_nonneg_left hx (pow_nonneg hl.le 3)]
    have hs : axial w * r^2 ≤ (1/P)*(axial w*axial w) + P*r^4 := by
      field_simp
      linarith only [sq_nonneg (axial w - P*r^2),sq_nonneg (axial w),sq_nonneg (P*r^2)]
    have hn : 0 ≤ (1/L) * (2*r^4 + (axial v * axial v)*(axial w * axial w)) := by
      simp only [← sq]; positivity
    unfold r at *
    linarith only [hs,hn,mul_le_mul_of_nonneg_left hb hp.le]
  have hu : |axial w| * r^3 ≤ 2*r^4 + (axial v * axial v)*(axial w * axial w) := by
    rcases le_total |axial w| (2*r) with hw|hw
    · linarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg hr 3),
        mul_nonneg (mul_self_nonneg (axial v)) (mul_self_nonneg (axial w))]
    have ha : |axial w|-|axial v| ≤ r := by
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      change |axial (w-v)| ≤ ‖v-w‖
      exact (abs_axial_le_norm _).trans_eq (norm_sub_rev _ _)
    have hb : r ≤ |axial v| := by linarith
    have ht := mul_le_mul (pow_le_pow_left₀ hr hb 2) (show r ≤ |axial w| by linarith) hr
      (sq_nonneg _)
    rw [sq_abs] at ht
    have hz := mul_le_mul_of_nonneg_right ht (abs_nonneg (axial w))
    rw [mul_assoc _ |axial w|,← sq |axial w|,sq_abs] at hz
    linarith only [hz,pow_nonneg hr 4]
  have he : axial w*r^2 ≤ (1/L)*(2*r^4 + (axial v*axial v)*(axial w*axial w)) := by
    field_simp
    linarith only [hu,mul_le_mul_of_nonneg_right (le_abs_self (axial w))
      (show 0 ≤ L*r^2 by positivity),mul_le_mul_of_nonneg_right h
      (show 0 ≤ |axial w| * r^2 by positivity)]
  exact he.trans (le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (by positivity) (mul_self_nonneg _)) (by positivity)))

theorem heat_pair_int (hn : ∀ v, 0 ≤ phys g v) :
    Integrable (tensorTest g (fun v w => axial w * ‖v-w‖^2)) := by
  have hi : Integrable (fun v => 1 * phys g v) := by simpa using mass_integrable g
  have hj := (tensorTest.prod g hi (normal_pressure_integrable g)).1
  refine (hj.add (relFourth_integrable hn)).mono' (show Continuous
    (tensorTest g (fun v w => axial w * ‖v-w‖^2)) by unfold tensorTest axial; fun_prop).aestronglyMeasurable ?_
  filter_upwards [] with p
  simp only [tensorTest,Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _),
    abs_of_nonneg (sq_nonneg ‖p.1-p.2‖),one_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hn _)
  apply mul_le_mul_of_nonneg_right _ (hn _)
  linarith only [sq_nonneg (|axial p.2|-‖p.1-p.2‖^2),sq_abs (axial p.2),
    sq_nonneg (axial p.2),pow_nonneg (norm_nonneg (p.1-p.2)) 4]

theorem Fluxes.heat_pair (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    2*density g ≤ ∫ p, tensorTest g (fun v w => axial w * ‖v-w‖^2) p := by
  have hi := heat_pair_int hn
  rw [Measure.volume_eq_prod] at hi
  rw [density,← integral_const_mul,Measure.volume_eq_prod,integral_prod _ hi]
  apply integral_mono ((mass_integrable _).const_mul _) hi.integral_prod_left
  intro v
  simp only [tensorTest,mul_right_comm _ (phys g v),integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.obstruction v) (hn v)

theorem Fluxes.probe_creation (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) (hL : 1 ≤ L) :
    density g ≤ 2*pressure m*L^3 * (∫ p, tensorTest g (normalProbe 3).gain p) +
      (1/L)*(2*relFourth g + pressure m ^ 2) := by
  have hi : Integrable (fun v => 1 * phys g v) := by simpa using mass_integrable g
  have hp := normal_pressure_integrable g
  obtain ⟨ha,ha'⟩ := tensorTest.prod g hi hp
  obtain ⟨hb,hb'⟩ := tensorTest.prod g hp hp
  have hc := ((normalProbe 3).created_eq g).1
  have hd := relFourth_integrable hn
  let A := tensorTest g (fun v w => 1*(axial w*axial w))
  let B := tensorTest g (fun v w => (axial v*axial v)*(axial w*axial w))
  let C := tensorTest g (normalProbe 3).gain
  let D := tensorTest g (fun v w => ‖v-w‖^4)
  have hj : Integrable (fun p => (1/pressure m)*A p + 2*pressure m*L^3*C p) :=
    (ha.const_mul _).add (hc.const_mul _)
  have hk : Integrable (fun p => 2*D p+B p) := (hd.const_mul _).add hb
  have hs : 2*density g ≤ ∫ p, ((1/pressure m)*A p + 2*pressure m*L^3*C p) +
      (1/L)*(2*D p+B p) := by
    refine (h.heat_pair hn).trans (integral_mono (heat_pair_int hn) (hj.add (hk.const_mul _)) ?_)
    rintro ⟨v,w⟩
    simp only [A,B,C,D,tensorTest]
    linarith only [mul_le_mul_of_nonneg_right (signed_heat_bound (pressure_pos m) hL v w)
      (mul_nonneg (hn v) (hn w))]
  rw [integral_add hj (hk.const_mul _),integral_add (ha.const_mul _) (hc.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (hd.const_mul _) hb,integral_const_mul] at hs
  have hm : (∫ v, 1 * phys g v) = density g := by simp [density]
  rw [ha',hb',h.normal,hm] at hs
  have hx : 1 / pressure m * (density g * pressure m) = density g := by
    have := pressure_pos m
    field_simp
  rw [hx] at hs
  unfold relFourth
  linarith only [hs]

theorem Fluxes.probe_reverse (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    (∫ p, tensorTest g (normalProbe 3).loss p) ≤ 12^4 * pressure m ^ 2 := by
  have hp := normal_pressure_integrable g
  obtain ⟨hi,he⟩ := tensorTest.prod g hp hp
  rw [← h.normal,sq,← he,← integral_const_mul]
  apply integral_mono ((normalProbe 3).reversed_eq g).1 (hi.const_mul _)
  rintro ⟨v,w⟩
  simp only [tensorTest]
  linarith only [mul_le_mul_of_nonneg_right (normalProbe_three_loss v w) (mul_nonneg (hn v) (hn w))]

end Shock
