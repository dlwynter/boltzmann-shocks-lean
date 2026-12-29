import Shock.FluxWindow

/-! A density peak carries definite flux on a narrow strip. Compare
this restricted flux to its value at a point of bounded density. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

variable {B R m : ℝ} {F : Path} {g : Y}
def strip (B R : ℝ) := wedge 0 (8*B/R)
theorem strip_meas (B R) : MeasurableSet (strip B R) := wedge_meas _ _
def stripFlux (B R : ℝ) := flux (unsigned (strip B R) 0)

theorem strip_high (hn : ∀ v, 0 ≤ phys g v) (hB : 0 < B) (hR : 0 < R) :
    stripFlux B R g ≤ 8*B/R * density g := by
  rw [density,← integral_const_mul]
  apply integral_mono ((unsigned_cubic (strip_meas _ _) (by decide : 0 ≤ 3)).flux_integrable _)
    ((mass_integrable g).const_mul _)
  intro v
  apply mul_le_mul_of_nonneg_right _ (hn v)
  simp only [unsigned,← mul_assoc,direction_eq,cut]
  by_cases hv : v ∈ strip B R
  · rw [indicator_of_mem hv,radial,pow_zero,mul_one]
    simpa [strip,wedge] using hv
  rw [indicator_of_notMem hv,mul_zero]
  positivity

theorem strip_low (hn : ∀ v, 0 ≤ phys g v) (hB : 0 < B) (hR : 0 < R) :
    8*B*density g ≤ 8*B*part (wedge 0 (1/(512*R))) 0 g +
      4096*B*R * stripFlux B R g + R*bulk 0 g := by
  have hi := (part_int (wedge_meas 0 (1/(512*R))) (by decide : 0 ≤ 4) g).const_mul (8*B)
  have hj := ((unsigned_cubic (strip_meas B R) (by decide : 0 ≤ 3)).flux_integrable g).const_mul
    (4096*B*R)
  have hk := (bulk_zero_int g).const_mul R
  rw [bulk_zero_eq]
  unfold stripFlux flux part density
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hi hj,← integral_add (show Integrable (fun v =>
      8*B*(cut (wedge 0 (1/(512*R))) 0 v * phys g v) +
      4096*B*R * (axial v * unsigned (strip B R) 0 v * phys g v)) volume from hi.add hj) hk]
  apply integral_mono ((mass_integrable g).const_mul _) ((hi.add hj).add hk)
  intro v
  simp only [Pi.add_apply,unsigned,← mul_assoc,direction_eq]
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hn _)
  have ht : 0 ≤ 4096*B*R*|axial v| * cut (strip B R) 0 v :=
    mul_nonneg (by positivity) (cut_nn _ _ _)
  by_cases hv : v ∈ wedge 0 (1/(512*R))
  · have he : cut (wedge 0 (1/(512*R))) 0 v = 1 := by rw [cut,indicator_of_mem hv,radial,pow_zero]
    rw [he,mul_one]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right ht) (by positivity)
  rw [cut,indicator_of_notMem hv,mul_zero,zero_add]
  by_cases hs : v ∈ strip B R
  · have he : 1/(512*R) < |axial v| := by
      have he : ¬ |axial v| ≤ 1/(512*R) * ‖v‖^0 := hv
      simpa only [pow_zero,mul_one,not_le] using he
    rw [div_lt_iff₀ (by positivity)] at he
    rw [cut,indicator_of_mem hs,radial,pow_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_left he.le hB.le,mul_nonneg hR.le (abs_nonneg (axial v))]
  have he : 8*B/R < |axial v| := by
    have he : ¬ |axial v| ≤ 8*B/R * ‖v‖^0 := hs
    simpa only [pow_zero,mul_one,not_le] using he
  rw [div_lt_iff₀ hR] at he
  linarith only [ht,he]

theorem Profile.peak_strip (hf : Profile m F) (hr : 0 < R) (hR : ∀ y, density (F y) ≤ R)
    (hb : 0 < B) (hB : ∀ y, bulk 0 (F y) ≤ B) {x : ℝ} (hx : R/2 ≤ density (F x))
    : 1/2048 ≤ stripFlux B R (F x) := by
  have ht : 1/(512*R)*R ≤ 1/2 := by field_simp; norm_num
  have hz := hf.slab_mass hR (by positivity) ht x
  have hs : part (wedge 0 (1/(512*R))) 0 (F x) ≤ R/8 :=
    hz.trans (by field_simp; linarith)
  apply le_of_mul_le_mul_left _ (mul_pos hb hr)
  linarith only [strip_low (hf.nonneg x) hb hr,mul_le_mul_of_nonneg_left hx hb.le,
    mul_le_mul_of_nonneg_left hs hb.le,mul_le_mul_of_nonneg_left (hB x) hr.le]

theorem uniform_density {B : ℝ} (hB : 1 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ {m : ℝ} {F : Path}, Profile m F → SlabBudget m B →
      ∀ x, density (F x) ≤ R := by
  obtain ⟨A,hA,ha⟩ := uniform_normal_flux hB
  have hb : 0 < B := zero_lt_one.trans_le hB
  let T := 32768*B
  have ht : 0 < T := by unfold T; positivity
  have ho := Probe.odds_pos T
  let ε := 1/(8192*48*Probe.odds T*A)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨D,hD,hd⟩ := density_point hB hε
  refine ⟨32768*A*D,by positivity,?_⟩
  intro m F hf hc x
  obtain ⟨g,hg,hm⟩ := hf.toSigned.compact.exists_isMaxOn ⟨left m,mem_insert _ _⟩
    continuous_density.continuousOn
  let R := density g
  have hu (y) : density (F y) ≤ R := hm (by simp)
  have hr : 0 < R := lt_of_lt_of_le (by norm_num)
    (((hf.toSigned.fluxes x).density_floor (hf.nonneg x)).trans (hu x))
  have he : ∃ y, R/2 ≤ density (F y) := by
    by_contra! hn
    have hx : R ≤ R/2 := hf.toSigned.extend_le hg continuous_density (fun y => (hn y).le)
    linarith
  obtain ⟨y,hy⟩ := he
  have hl := hf.peak_strip hr hu hA (ha hf hc) hy
  obtain ⟨a,ha',hρ,hi⟩ := hd hf hc y
  have hx := hf.strip_growth hc.toBudget ha' (ha hf hc) ht (strip_meas A R)
  change stripFlux A R (F y) ≤ stripFlux A R (F a) + _ + _ at hx
  have hw := mul_le_mul_of_nonneg_left hi (show 0 ≤ 48*Probe.odds T*A by positivity)
  rw [show 48*Probe.odds T*A*ε = 1/8192 by unfold ε; field_simp] at hw
  rw [show 4*B/T = 1/8192 by unfold T; field_simp; ring] at hx
  have hk : 1/4096 ≤ stripFlux A R (F a) := by linarith only [hl,hx,hw]
  have hs := hk.trans (strip_high (hf.nonneg a) hA hr)
  rw [div_mul_eq_mul_div,le_div_iff₀ hr] at hs
  exact (hu x).trans (by linarith only [hs,mul_le_mul_of_nonneg_left hρ hA.le])

theorem no_cold_concentration (M : ℝ) : NoColdConcentration M := by
  obtain ⟨B,hB,hb⟩ := slabBudget_exists M
  obtain ⟨R,hR,hr⟩ := uniform_density hB
  exact ⟨5/8,R,by norm_num,hR,fun m hm _ hf x =>
    ⟨(hf.toSigned.fluxes x).density_floor (hf.nonneg x),hr hf (hb m hm) x⟩⟩

end Shock
