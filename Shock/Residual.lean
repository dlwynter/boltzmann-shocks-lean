import Shock.Isolation
import Shock.Flight
import Shock.Flux

/-! The flux-corrected continuation equation, with signed inputs. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
namespace Shock

def psi : Fin 5 → V → ℝ := ![fun _ => 1, axial, fun v => ‖v‖^2,
  fun v => v 0, fun v => v 1]

theorem psi_invariant (i) : Invariant (psi i) := by
  fin_cases i
  · exact invariant_mass
  · exact invariant_coord (Fin.last 2)
  · exact invariant_energy
  · exact invariant_coord 0
  · exact invariant_coord 1

theorem psi_le (i) (v) : |psi i v| ≤ E v := by
    fin_cases i
    · simpa [psi] using one_le_E v
    · exact (abs_axial_le_norm v).trans (norm_le_E v)
    · change |‖v‖^2| ≤ E v
      rw [abs_of_nonneg (sq_nonneg _)]
      unfold E
      linarith
    · exact (coord_bound8 v 0).trans (norm_le_E v)
    · exact (coord_bound8 v 1).trans (norm_le_E v)

theorem psi_bound (i) (v) : |psi i v| ≤ 1 * E v ^ 2 := by
  rw [one_mul,sq]
  exact (psi_le i v).trans (le_mul_of_one_le_right (E_pos _).le (one_le_E _))

theorem psi_int (i) (g : Y) : Integrable (fun v => psi i v * phys g v) :=
  test_integrable (psi_invariant i).meas (psi_bound i) g

structure Columns where
  col : Fin 5 → Y
  dual : ∀ i j, (∫ v, psi i v * phys (col j) v) = if i=j then 1 else 0

def defect (m : ℝ) (i : Fin 5) (g : Y) := flux (psi i) g - flux (psi i) (left m)

theorem continuous_defect (m i) : Continuous (defect m i) :=
  (psi_invariant i).toCubic.flux_continuous.sub continuous_const

def force (B : Columns) (m : ℝ) (g : Y) (v : V) :=
  velocityQ (phys g) v - ∑ j, defect m j g * phys (B.col j) v

theorem continuous_force (B m v) : Continuous (fun g => force B m g v) :=
  (continuous_Q v).sub (continuous_finsetSum _ fun j _ =>
    (continuous_defect m j).mul continuous_const)

def Fixed (B : Columns) (m : ℝ) (F : Path) :=
  ∀ v x, phys (F x) v = flight (axial v) (bracket v)
    (fun z => bracket v * phys (F z) v + force B m (F z) v) x

def residualZeros (B : Columns) (M : ℝ) : Set (ℝ × Deviation) :=
  {p | p.1 ∈ Icc 1 M ∧ Fixed B p.1 (reconstruct p.1 p.2) ∧ Phase p.1 (reconstruct p.1 p.2)}

variable {B : Columns} {m : ℝ} {F : Path}

theorem fixed_iff_balance (B : Columns) (hu : Tendsto F atBot (𝓝 (left m)))
    (hd : Tendsto F atTop (𝓝 (right m))) :
    Fixed B m F ↔ ∀ v,
      (∀ x y, x < y → axial v * (phys (F y) v - phys (F x) v) =
        ∫ z in x..y, force B m (F z) v) ∧ (axial v = 0 → ∀ x, force B m (F x) v = 0) := by
  have hb {φ : Y → ℝ} (hc : Continuous φ) : ∃ D, ∀ x, |φ (F x)| ≤ D := by
    obtain ⟨D,hD⟩ := (compact_ends F.continuous hu hd).bddAbove_image hc.abs.continuousOn
    exact ⟨D,fun x => hD ⟨_,Or.inr (Or.inr (mem_range_self x)),rfl⟩⟩
  apply forall_congr'
  intro v
  obtain ⟨_,h₁⟩ := hb (phys_continuous_left v)
  obtain ⟨_,h₂⟩ := hb (continuous_force B m v)
  have hr := (continuous_force B m v).comp F.continuous
  exact (fixed_flight_iff (zero_lt_one.trans_le (one_le_bracket v))
    ((phys_continuous_left v).comp F.continuous) hr h₁ h₂).trans (along_iff_balance hr)

theorem force_expand (B m g i v) :
    psi i v * force B m g v = psi i v * velocityQ (phys g) v -
      ∑ j, defect m j g * (psi i v * phys (B.col j) v) := by
  simp only [force,mul_sub,Finset.mul_sum,mul_left_comm (psi i v)]

theorem force_on (B m) (F : Path) (a b : ℝ) (i) :
    Integrable (fun p : ℝ × V => psi i p.2 * force B m (F p.1) p.2)
      ((volume.restrict (Ioc a b)).prod volume) := by
  simp_rw [force_expand]
  apply ((psi_invariant i).toCubic.Q_on F a b).sub
  exact integrable_finsetSum _ fun j _ =>
    (((continuous_defect m j).comp F.continuous).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_prod
      (psi_int i (B.col j))

theorem force_test (B m) (F : Path) (x : ℝ) (i) :
    (∫ v, psi i v * force B m (F x) v) = -defect m i (F x) := by
  have h := psi_invariant i
  have hi : Integrable (fun v => psi i v * velocityQ (phys (F x)) v) := by
    apply ((integrable_inv_E_pow 2 le_rfl).const_mul (2*1*qBound ‖F‖)).mono'
      (h.meas.mul ((measurable_path_Q F).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    exact Eventually.of_forall (h.toCubic.Q_majorant F x)
  have hj := fun j => (psi_int i (B.col j)).const_mul (defect m j (F x))
  simp_rw [force_expand]
  rw [integral_sub hi (integrable_finsetSum _ fun j _ => hj j),h.cancel,
    integral_finsetSum _ fun j _ => hj j]
  simp [integral_const_mul,B.dual]


theorem Fixed.defect_eq_zero (hf : Fixed B m F) (hu : Tendsto F atBot (𝓝 (left m)))
    (hd : Tendsto F atTop (𝓝 (right m))) (i) (x : ℝ) : defect m i (F x) = 0 := by
  let e (t) := defect m i (F t)
  have hc : Continuous e := (continuous_defect m i).comp F.continuous
  have hb (a b : ℝ) (hab : a < b) : e b - e a = ∫ z in a..b, -e z := by
    have ht (z) : -e z = ∫ v, psi i v * force B m (F z) v := (force_test B m F z i).symm
    simp_rw [ht]
    unfold e defect
    have h := (psi_invariant i).toCubic
    rw [sub_sub_sub_cancel_right,flux,flux,← integral_sub (h.flux_integrable _) (h.flux_integrable _),
      intervalIntegral.integral_of_le hab.le,integral_integral_swap (force_on B m F a b i)]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [integral_const_mul,← intervalIntegral.integral_of_le hab.le,
      ← (((fixed_iff_balance B hu hd).mp hf) v).1 a b hab]
    ring
  have he (t) : HasDerivAt e (-e t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hc.neg.intervalIntegrable (t-1) t)
      hc.neg.stronglyMeasurable.stronglyMeasurableAtFilter hc.neg.continuousAt
    refine (h.add_const (e (t-1))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show t-1 < t by linarith)] with y hy
    simp only [Pi.neg_apply]
    rw [← hb _ _ hy,sub_add_cancel]
  have ha : Antitone (fun t => e t * e t) := antitone_of_hasDerivAt_nonpos
    (fun t => (he t).mul (he t)) (by intro t; change -e t * e t + e t * -e t ≤ 0; nlinarith [sq_nonneg (e t)])
  have hl : Tendsto e atBot (𝓝 0) := by
    have hh := ((continuous_defect m i).tendsto _).comp hu
    rwa [show defect m i (left m) = 0 from sub_self _] at hh
  have hle := ge_of_tendsto (hl.mul hl) (Eventually.mono (eventually_le_atBot x) fun _ hy => ha hy)
  change e x = 0
  nlinarith

theorem fixed_iff_signed (B : Columns) (hu : Tendsto F atBot (𝓝 (left m)))
    (hd : Tendsto F atTop (𝓝 (right m))) : Fixed B m F ↔ Signed m F := by
  constructor
  · intro hf
    have h := (fixed_iff_balance B hu hd).mp hf
    simp only [force,hf.defect_eq_zero hu hd,zero_mul,Finset.sum_const_zero,sub_zero] at h
    exact ⟨⟨fun a b hab v => (h v).1 a b hab,fun x v hv => (h v).2 hv x⟩,hu,hd⟩
  intro hs
  have he (i x) : defect m i (F x) = 0 := sub_eq_zero.mpr (hs.flux_eq (psi_invariant i) x)
  apply (fixed_iff_balance B hu hd).mpr
  simp only [force,he,zero_mul,Finset.sum_const_zero,sub_zero]
  exact fun v => ⟨fun a b h => hs.balance a b h v,fun hv x => hs.grazing x v hv⟩

theorem residual_eq_signed (B : Columns) (M : ℝ) : residualZeros B M = signedProfiles M := by
  ext ⟨m,h⟩
  simp only [residualZeros,signedProfiles,mem_ofPred_eq,
    fixed_iff_signed B (reconstruct_bot m h) (reconstruct_top m h)]

theorem residual_isolation (B : Columns) (M : ℝ) :
    ∃ U : Set (ℝ × Deviation), IsOpen U ∧ residualZeros B M ∩ U = phasedProfiles M := by
  rw [residual_eq_signed]
  exact signed_isolation M

end Shock
