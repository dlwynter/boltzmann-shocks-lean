import Shock.Polarization
import Shock.Transport

/-! The mixed gain gains velocity regularity even when one argument
varies only in the weighted L² metric. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

variable {ι : Type} {l : Filter ι} {B : ℝ} {g : Y} {v : V}

theorem cross_scalar (g h k u : Y) (v w : V) :
    |crossGain g h v - crossGain k u w| ≤ ‖avg g h v v - avg k u w w‖ := by
  have hx := congrArg norm (congrArg₂ (· - ·) (avg_polar g h v) (avg_polar k u w))
  rw [← mul_sub,norm_mul,← Complex.ofReal_sub,← mul_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] at hx
  norm_num at hx
  linarith only [hx,mul_le_mul_of_nonneg_right (show 2 ≤ Real.pi by linarith [Real.pi_gt_three])
    (abs_nonneg (crossGain g h v - crossGain k u w)),norm_nonneg (avg g h v v - avg k u w w)]

theorem size_le {h : Y} (hb : ‖h‖ ≤ B) : size h ≤ B * Real.sqrt velocityMass :=
  (size_bound _).trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

theorem cross_tends {G H K : ι → Y} {V' : ι → V} (hg : Tendsto G l (𝓝 g))
    (hv : Tendsto V' l (𝓝 v)) (hh : ∀ i, ‖H i‖ ≤ B) (_hB : 0 ≤ B)
    (hk : Tendsto (fun i => size (H i-K i)) l (𝓝 0)) :
    Tendsto (fun i => crossGain (G i) (H i) (V' i) - crossGain g (K i) v) l (𝓝 0) := by
  let A := 2*velocityMass+4
  let D := B * Real.sqrt velocityMass
  let R := ‖v‖+1
  let L := gainFactor R
  have hm := velocityMass_nonneg
  have ha : 0 ≤ A := by unfold A; positivity
  have hl : 0 ≤ L := by unfold L gainFactor R; positivity
  have hn : Tendsto (fun i => ‖G i-g‖) l (𝓝 0) := by simpa using (hg.sub_const g).norm
  have ht : Tendsto (fun i => Real.sqrt ‖V' i-v‖) l (𝓝 0) := by simpa using (hv.sub_const v).norm.sqrt
  have he : Tendsto (fun i => A*(‖G i-g‖*Real.sqrt velocityMass)*D +
      (2*L*(size g*D)*Real.sqrt ‖V' i-v‖ + A*size (H i-K i)*size g)) l (𝓝 0) := by
    simpa using (((hn.mul_const (Real.sqrt velocityMass)).const_mul A).mul_const D).add
      ((ht.const_mul (2*L*(size g*D))).add ((hk.const_mul A).mul_const (size g)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hv.norm.eventually (gt_mem_nhds
    (show ‖v‖ < R by unfold R; linarith))] with i hi
  rw [Real.norm_eq_abs]
  refine (cross_scalar _ _ _ _ _ _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (avg g (H i) (V' i) (V' i)) _).trans (add_le_add ?_ ?_))
  · exact (avg_input _ _ _ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (size_bound _) ha) (size_le (hh i)) (size_nn _) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (avg g (H i) v v) _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (avg g (H i) v (V' i)) _).trans ?_
    have h₁ := avg_velocity g (H i) (V' i) v (V' i) hi.le
    rw [avg_swap g (H i) v (V' i),avg_swap g (H i) v v]
    have h₂ := avg_velocity (H i) g (V' i) v v (show ‖v‖ ≤ R by unfold R; linarith)
    have hh' := size_le (hh i)
    rw [avg_swap g (H i) v (V' i)] at h₁
    unfold L at hl
    unfold L D
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh'
      (mul_nonneg (mul_nonneg hl (size_nn g)) (Real.sqrt_nonneg ‖V' i-v‖))]
  rw [avg_swap,avg_swap g (K i)]
  exact avg_input _ _ _ _ _

theorem freq_shift (g : Y) (v w : V) :
    |frequency8 (phys g) v - frequency8 (phys g) w| ≤ ‖v-w‖ * (‖g‖ * velocityMass) := by
  rw [frequency8,frequency8,← integral_sub (frequency_integrable _ _) (frequency_integrable _ _),
    velocityMass,← integral_const_mul,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (((integrable_inv_E_pow 2 le_rfl).const_mul _).const_mul _)
  filter_upwards [] with p
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  have hh : |‖v-p‖ - ‖w-p‖| ≤ ‖v-w‖ := by simpa using abs_norm_sub_norm_le (v-p) (w-p)
  refine mul_le_mul hh ?_ (abs_nonneg _) (norm_nonneg _)
  rw [le_mul_inv_iff₀ (pow_pos (E_pos _) _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_E p) (by decide : 2 ≤ 4))
    (abs_nonneg _)).trans (phys_bound _ _)

theorem freq_tends {H K : ι → Y} {V' : ι → V} (hv : Tendsto V' l (𝓝 v))
    (hh : ∀ i, ‖H i‖ ≤ B) (hk : Tendsto (fun i => size (H i-K i)) l (𝓝 0)) :
    Tendsto (fun i => frequency8 (phys (H i)) (V' i) - frequency8 (phys (K i)) v) l (𝓝 0) := by
  have ht := (((hv.sub_const v).norm.mul_const (B*velocityMass)).add
    ((hk.const_mul (Real.sqrt velocityMass)).const_mul (1+‖v‖)))
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (frequency8 (phys (H i)) v) _).trans (add_le_add
    ((freq_shift _ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hh _) velocityMass_nonneg) (norm_nonneg _))) (freq_input _ _ le_rfl))

theorem cross_cont (g h : Y) : Continuous (crossGain g h) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hz : size 0 = 0 := le_antisymm ((size_bound _).trans_eq (by simp)) (size_nn _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (cross_tends (G := fun _ => g)
      (H := fun _ => h) (K := fun _ => h) tendsto_const_nhds (tendsto_id (x := 𝓝 v))
      (fun _ => le_rfl) (norm_nonneg _) (by simp [hz])))

theorem freq_cont (h : Y) : Continuous (frequency8 (phys h)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hz : size 0 = 0 := le_antisymm ((size_bound _).trans_eq (by simp)) (size_nn _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (freq_tends
      (H := fun _ => h) (K := fun _ => h) (tendsto_id (x := 𝓝 v))
      (fun _ => le_rfl) (by simp [hz])))
end Shock
