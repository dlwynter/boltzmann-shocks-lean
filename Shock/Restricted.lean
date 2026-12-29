import Shock.Tests
import Shock.Loss
import Shock.Povzner
/-! Cone and band estimates for restricted moments. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

def cut (s : Set V) (k : ℕ) := s.indicator (radial k)
def part (s : Set V) (k : ℕ) (g : Y) := ∫ v, cut s k v * phys g v

variable {s : Set V} {k : ℕ} {g : Y} {m t : ℝ}

theorem cut_nn (s k v) : 0 ≤ cut s k v := indicator_nonneg (fun _ _ => radial_nn _ _) _
theorem cut_le (s k v) : cut s k v ≤ ‖v‖^k := indicator_le_self' (fun _ _ => radial_nn _ _) _

theorem cut_cubic (hs : MeasurableSet s) (hk : k ≤ 3) : Cubic (cut s k) 1 := by
  have h := radial_cubic hk
  refine ⟨h.meas.indicator hs,h.nn,fun v => ?_⟩
  rw [abs_of_nonneg (cut_nn _ _ _)]
  exact (cut_le _ _ _).trans ((le_abs_self _).trans (h.bound v))

theorem part_int (hs : MeasurableSet s) (hk : k ≤ 4) (g : Y) :
    Integrable (fun v => cut s k v * phys g v) := by
  apply ((moment_integrable k hk g).indicator hs).congr
  filter_upwards [] with v
  by_cases hv : v ∈ s <;> simp [cut,radial,hv]

theorem part_nonneg (hn : ∀ v, 0 ≤ phys g v) (s k) : 0 ≤ part s k g :=
  integral_nonneg fun _ => mul_nonneg (cut_nn _ _ _) (hn _)

theorem part_le (hs : MeasurableSet s) (hk : k ≤ 4) (hn : ∀ v, 0 ≤ phys g v) :
    part s k g ≤ moment k g :=
  integral_mono (part_int hs hk _) (moment_integrable _ hk _) fun _ =>
    mul_le_mul_of_nonneg_right (cut_le _ _ _) (hn _)

theorem part_univ (k : ℕ) (g : Y) : part univ k g = moment k g := by
  simp [part,cut,radial,moment]

theorem cone_gain (hs : MeasurableSet s) (hk : k = 0 ∨ k = 3)
    (hn : ∀ v, 0 ≤ phys g v) (ht : 0 ≤ t) (hsub : s ⊆ cone t) :
    gainTest (cut s k) g ≤ 12*t * (density g * moment (k+1) g) := by
  have hc := cut_cubic hs (show k ≤ 3 by omega)
  suffices ∀ v w, birth (cut s k) v w ≤ 6*t * (‖v‖^(k+1)+‖w‖^(k+1)) by
    linarith only [hc.birth_le hn (show k+1 ≤ 4 by omega) this]
  intro v w
  let L := Real.sqrt (‖v‖^2+‖w‖^2)
  have hL : 0 ≤ L := by unfold L; positivity
  have he : L^2 = ‖v‖^2+‖w‖^2 := Real.sq_sqrt (by positivity)
  have hp (p : V) (hb : ‖p‖^2 ≤ ‖v‖^2+‖w‖^2) (hz : cut s k p ≠ 0) :
      |axial p| ≤ t*L ∧ cut s k p ≤ L^k := by
    have hm : p ∈ s := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have hu : ‖p‖ ≤ L := Real.le_sqrt_of_sq_le hb
    exact ⟨le_trans (hsub hm) (mul_le_mul_of_nonneg_left hu ht),
      (cut_le _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hu _)⟩
  refine (hc.slab (cut_nn _ _) v w (mul_nonneg ht hL) (pow_nonneg hL _) hp).trans ?_
  rcases hk with rfl|rfl <;> norm_num
  · have hy : L ≤ ‖v‖+‖w‖ := by nlinarith [norm_nonneg v,norm_nonneg w]
    linarith only [mul_le_mul_of_nonneg_left hy ht,mul_nonneg ht hL]
  linarith only [congrArg (fun x => t*x^2) he,mul_nonneg ht (sq_nonneg (‖v‖^2-‖w‖^2))]

theorem slab_gain (hs : MeasurableSet s) (hn : ∀ v, 0 ≤ phys g v)
    (ht : 0 ≤ t) (hsub : ∀ v ∈ s, |axial v| ≤ t) :
    gainTest (cut s 0) g ≤ 3*t * density g ^ 2 := by
  have hc := cut_cubic hs (by decide : 0 ≤ 3)
  have hp (v w) : birth (cut s 0) v w ≤ 3*t/2 * (‖v‖^0+‖w‖^0) := by
    refine (hc.slab (cut_nn _ _) v w ht zero_le_one ?_).trans_eq (by ring)
    intro p _ hz
    have hm : p ∈ s := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    exact ⟨hsub p hm,by simpa using cut_le s 0 p⟩
  have h := hc.birth_le hn (by decide : 0 ≤ 4) hp
  simp only [moment,pow_zero,one_mul] at h
  unfold density at *
  linarith only [h]

end Shock
