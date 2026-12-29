import Shock.Absolute

/-! Dyadic removal of the grazing set. The exponent l is one for
velocity cones, zero for parallel slabs. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

def wedge (l : ℕ) (t : ℝ) := {v : V | |axial v| ≤ t*‖v‖^l}
theorem wedge_meas (l t) : MeasurableSet (wedge l t) :=
  measurableSet_le (by unfold axial; fun_prop) (by fun_prop)

theorem axial_ae : ∀ᵐ v : V, axial v ≠ 0 := by
  let L : V →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (Fin.last 2)
  have he : LinearMap.ker L ≠ ⊤ := by
    rw [Ne,LinearMap.ker_eq_top]
    intro h
    have hx : axial (axis 1) = 0 := DFunLike.congr_fun h (axis 1)
    simp at hx
  exact ae_iff.mpr (by
    simp only [not_not]
    rw [show {v : V | axial v = 0} = (LinearMap.ker L : Set V) by ext; rfl]
    exact Measure.addHaar_submodule volume _ he)

variable {g : Y} {l k : ℕ} {t C : ℝ}


/-- Intersect every band with the same measurable velocity region. -/
def band (A : Set V) (l : ℕ) (t : ℝ) := A ∩ wedge l t
variable {A : Set V}
theorem band_meas (hA : MeasurableSet A) (l : ℕ) (t : ℝ) :
    MeasurableSet (band A l t) := hA.inter (wedge_meas l t)

theorem band_limit (hA : MeasurableSet A) (hn : ∀ v, 0 ≤ phys g v) (hk : k ≤ 4) (l : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => part (band A l (t*(1/2)^n)) k g) atTop (𝓝 0) := by
  have hi := moment_integrable k hk g
  rw [← integral_zero V ℝ]
  apply tendsto_integral_of_dominated_convergence (fun v => ‖v‖^k * phys g v)
    (fun n => (part_int (band_meas hA l (t*(1/2)^n)) hk g).aestronglyMeasurable) hi
  · intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cut_nn _ _ _) (hn _))]
    exact mul_le_mul_of_nonneg_right (cut_le _ _ _) (hn _)
  filter_upwards [axial_ae] with v hv
  have hu : Tendsto (fun n : ℕ => t*(1/2)^n * ‖v‖^l) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul t).mul_const (‖v‖^l)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu.eventually (gt_mem_nhds (abs_pos.mpr hv))] with n h
  have hx : v ∉ band A l (t*(1/2)^n) := fun ha => (not_le.mpr h) ha.2
  simp only [cut,indicator_of_notMem hx,zero_mul]

def forward := {v : V | 0 ≤ axial v}
theorem forward_meas : MeasurableSet forward :=
  measurableSet_le measurable_const (by unfold axial; fun_prop)

theorem band_step (hA : MeasurableSet A) (hn : ∀ v, 0 ≤ phys g v) (hk : k ≤ 3) (hl : k+l ≤ 4)
    (ht : 0 < t)
    (hf : ∀ s, MeasurableSet s → s ⊆ band A l t → |flux (cut s k) g| ≤ C*t^2) :
    part (band A l t) (k+l) g ≤ part (band A l (t/2)) (k+l) g + 4*C*t := by
  let p := band A l t ∩ forward
  let q := band A l t \ forward
  have hp : MeasurableSet p := (band_meas hA _ _).inter forward_meas
  have hq : MeasurableSet q := (band_meas hA _ _).diff forward_meas
  have hi := part_int (band_meas hA l t) hl g
  have hj := part_int (band_meas hA l (t/2)) hl g
  have h₁ := (cut_cubic hp hk).flux_integrable g
  have h₂ := (cut_cubic hq hk).flux_integrable g
  have hw (v : V) : cut p k v - cut q k v = direction v * cut (band A l t) k v := by
    by_cases h : v ∈ band A l t <;> by_cases ha : 0 ≤ axial v <;>
      simp [cut,direction,p,q,forward,h,ha]
  have he : t/2 * (part (band A l t) (k+l) g - part (band A l (t/2)) (k+l) g) ≤
      flux (cut p k) g - flux (cut q k) g := by
    unfold part flux
    rw [← integral_sub hi hj,← integral_const_mul,← integral_sub h₁ h₂]
    apply integral_mono ((hi.sub hj).const_mul _) (h₁.sub h₂)
    intro v
    simp only [Pi.sub_apply,← sub_mul,← mul_sub,hw,← mul_assoc,direction_eq]
    apply mul_le_mul_of_nonneg_right _ (hn v)
    by_cases hv : v ∈ band A l (t/2)
    · have hx : cut (band A l t) (k+l) v ≤ cut (band A l (t/2)) (k+l) v := by
        rw [cut,cut,indicator_of_mem hv]
        exact cut_le _ _ _
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)).trans
        (mul_nonneg (abs_nonneg _) (cut_nn _ _ _))
    by_cases ha : v ∈ band A l t
    · have hx : t/2 * ‖v‖^l < |axial v| :=
        lt_of_not_ge (fun h => hv ⟨ha.1,h⟩)
      simp only [cut,indicator_of_mem ha,indicator_of_notMem hv,radial,pow_add,sub_zero]
      linarith only [mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg v) k)]
    simp [cut,ha,hv]
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,(abs_le.mp (hf p hp inter_subset_left)).2,
    (abs_le.mp (hf q hq sdiff_subset)).1]

theorem band_bound (hA : MeasurableSet A) (hn : ∀ v, 0 ≤ phys g v) (hk : k ≤ 3) (hl : k+l ≤ 4)
    (ht : 0 < t)
    (hf : ∀ u, 0 < u → u ≤ t → ∀ s, MeasurableSet s → s ⊆ band A l u →
      |flux (cut s k) g| ≤ C*u^2) :
    part (band A l t) (k+l) g ≤ 8*C*t := by
  let u (n : ℕ) := t*(1/2)^n
  have hx (n) : part (band A l t) (k+l) g + 8*C*u n ≤
      part (band A l (u n)) (k+l) g + 8*C*t := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hu : 0 < u n := by unfold u; positivity
      have hv : u n ≤ t := mul_le_of_le_one_right ht.le
        (pow_le_one₀ (by norm_num) (by norm_num))
      have he : u (n+1) = u n/2 := by unfold u; rw [pow_succ]; ring
      rw [he]
      linarith only [ih,band_step hA hn hk hl hu (hf _ hu hv)]
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul t
  have he := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.add (hu.const_mul (8*C)))
    ((band_limit hA hn hl l t).add_const (8*C*t)) hx
  simpa using he

theorem wedge_bound (hn : ∀ v, 0 ≤ phys g v) (hk : k ≤ 3) (hl : k+l ≤ 4)
    (ht : 0 < t)
    (hf : ∀ u, 0 < u → u ≤ t → ∀ s, MeasurableSet s → s ⊆ wedge l u →
      |flux (cut s k) g| ≤ C*u^2) :
    part (wedge l t) (k+l) g ≤ 8*C*t := by
  simpa only [band,univ_inter] using band_bound MeasurableSet.univ hn hk hl ht
    (C := C) (fun u hu hu' s hs h => hf u hu hu' s hs (h.trans inter_subset_right))

end Shock
