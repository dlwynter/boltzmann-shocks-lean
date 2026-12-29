import Shock.Averages

/-! Absolute fluxes and their crude production estimates. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

def direction (v : V) : ℝ := if 0 ≤ axial v then 1 else -1
def unsigned (s : Set V) (k : ℕ) (v : V) := direction v * cut s k v
def bulk (k : ℕ) := flux (unsigned univ k)
variable {s : Set V} {k : ℕ} {g : Y} {F : Path} {m B a b : ℝ}

theorem direction_eq (v : V) : axial v * direction v = |axial v| := by
  unfold direction
  split
  · rw [abs_of_nonneg (by assumption),mul_one]
  rw [abs_of_neg (lt_of_not_ge (by assumption))]; ring

theorem abs_unsigned (s k v) : |unsigned s k v| = cut s k v := by
  rw [unsigned,abs_mul,abs_of_nonneg (cut_nn _ _ _)]
  simp [direction,apply_ite abs]

theorem unsigned_cubic (hs : MeasurableSet s) (hk : k ≤ 3) : Cubic (unsigned s k) 1 := by
  have h := cut_cubic hs hk
  have hd : Measurable direction :=
    measurable_const.ite (measurableSet_le measurable_const (by unfold axial; fun_prop)) measurable_const
  refine ⟨hd.mul h.meas,h.nn,fun v => ?_⟩
  rw [abs_unsigned]
  exact (le_abs_self _).trans (h.bound v)

theorem unsigned_eq (s k g) :
    flux (unsigned s k) g = ∫ v, |axial v| * cut s k v * phys g v := by
  simp only [flux,unsigned,← mul_assoc,direction_eq]

theorem bulk_le (hk : k ≤ 3) (hn : ∀ v, 0 ≤ phys g v) :
    bulk k g ≤ moment (k+1) g := by
  unfold bulk flux
  apply integral_mono (unsigned_cubic MeasurableSet.univ hk |>.flux_integrable _)
    (moment_integrable _ (by omega) _)
  intro v
  simp only [unsigned,← mul_assoc,direction_eq,cut,indicator_of_mem (mem_univ v),radial,pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_axial_le_norm v) (by positivity)) (hn v)

theorem bulk_nonneg (hn : ∀ v, 0 ≤ phys g v) (k : ℕ) : 0 ≤ bulk k g := by
  rw [bulk,unsigned_eq]
  exact integral_nonneg fun v => mul_nonneg (mul_nonneg (abs_nonneg _) (cut_nn _ _ _)) (hn v)

theorem radial_loss (hk : k = 0 ∨ k = 3) (hn : ∀ v, 0 ≤ phys g v) :
    lossTest (radial k) g ≤ 4 * activity (k+1) g := by
  have hc := radial_cubic (show k ≤ 3 by omega)
  obtain ⟨hi,he⟩ := hc.death g
  obtain ⟨hj,hj'⟩ := tensorTest.sum g (show k+1 ≤ 4 by omega)
  rw [he,activity,show 4 * (density g * moment (k+1) g) = 2 * (2*density g*moment (k+1) g) by ring,
    ← hj',← integral_const_mul]
  apply integral_mono hi (hj.const_mul _)
  rintro ⟨v,w⟩
  simp only [tensorTest,death,radial,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn w)
  apply mul_le_mul_of_nonneg_right _ (hn v)
  rcases le_total ‖v‖ ‖w‖ with h|h
  · have hu := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h k)
      (show ‖v-w‖ ≤ 2*‖w‖ by linarith [norm_sub_le v w]) (norm_nonneg _) (by positivity)
    rw [pow_succ,pow_succ]
    linarith only [hu,show 0 ≤ ‖v‖^k * ‖v‖ by positivity]
  have hu := mul_le_mul_of_nonneg_left (show ‖v-w‖ ≤ 2*‖v‖ by linarith [norm_sub_le v w])
    (pow_nonneg (norm_nonneg v) k)
  rw [pow_succ,pow_succ]
  linarith only [hu,show 0 ≤ ‖w‖^k * ‖w‖ by positivity]

theorem unsigned_change (hs : MeasurableSet s) (hk : k ≤ 3) (hn : ∀ v, 0 ≤ phys g v) :
    |changeTest (unsigned s k) g| ≤ gainTest (radial k) g + lossTest (radial k) g := by
  have hr := radial_cubic hk
  have hu := unsigned_cubic hs hk
  rw [hu.change]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold gainTest
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hu.gain g).1.abs (hr.gain g).1 ?_)
    intro v
    have hi : 0 ≤ GainV (phys g) v := integral_nonneg (gainTerm_nonneg hn _)
    simp only [abs_mul,abs_unsigned,abs_of_nonneg hi]
    exact mul_le_mul_of_nonneg_right (cut_le _ _ _) hi
  unfold lossTest
  refine abs_integral_le_integral_abs.trans (integral_mono (hu.loss g).abs (hr.loss g) ?_)
  intro v
  have hi := mul_nonneg (hn v) (frequency8_nonneg hn v)
  simp only [abs_mul,abs_unsigned,abs_of_nonneg (hn v),abs_of_nonneg (frequency8_nonneg hn v)]
  exact mul_le_mul_of_nonneg_right (cut_le _ _ _) hi

theorem crude_change (hs : MeasurableSet s) (hk : k = 0 ∨ k = 3) (hn : ∀ v, 0 ≤ phys g v) :
    |changeTest (unsigned s k) g| ≤ 16*activity (k+1) g := by
  have hg := cone_gain MeasurableSet.univ hk hn zero_le_one
    (fun v _ => (show |axial v| ≤ 1 * ‖v‖ by simpa using abs_axial_le_norm v))
  rw [show cut univ k = radial k by simp [cut],mul_one] at hg
  have he := unsigned_change hs (show k ≤ 3 by omega) hn
  change gainTest (radial k) g ≤ 12 * activity (k+1) g at hg
  linarith only [he,hg,radial_loss hk hn]

end Shock
