import Shock.Residual
import Shock.Fredholm.Maxwellian

/-! Smooth, compactly supported right inverse for all five moments. -/
noncomputable section
open MeasureTheory Set HardSpheres
open scoped ContDiff
namespace Shock

abbrev Coeff := Fin 5 → ℝ

def polynomial (c : Coeff) (v : V) := c 0 + c 1 * axial v + c 2 * ‖v‖^2 + c 3 * v 0 + c 4 * v 1

def trial (c : Coeff) (v : V) := polynomial c v * Real.smoothTransition (4 - ‖v‖^2)

theorem trial_smooth (c) : ContDiff ℝ ∞ (trial c) := by
  have hn : ContDiff ℝ ∞ (fun v : V => ‖v‖^2) := contDiff_id.norm_sq ℝ
  have ha : ContDiff ℝ ∞ axial := (EuclideanSpace.proj (Fin.last 2) : V →L[ℝ] ℝ).contDiff
  have h₀ : ContDiff ℝ ∞ (fun v : V => v 0) := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff
  have h₁ : ContDiff ℝ ∞ (fun v : V => v 1) := (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff
  exact ((((contDiff_const.add (contDiff_const.mul ha)).add (contDiff_const.mul hn)).add
    (contDiff_const.mul h₀)).add (contDiff_const.mul h₁)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hn))

theorem trial_support (c) : HasCompactSupport (trial c) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:V) 2)
  intro v hv
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hv
  rw [trial,Real.smoothTransition.zero_of_nonpos (by nlinarith),mul_zero]

def column (c : Coeff) : Y :=
   { toFun := fun v => W v * trial c v
     continuous_toFun := (show Continuous W by unfold W E; fun_prop).mul (trial_smooth c).continuous
     zero_at_infty' := (show HasCompactSupport (W * trial c) from (trial_support c).mul_left).is_zero_at_infty }

@[simp] theorem phys_column (c v) : phys (column c) v = trial c v :=
  mul_div_cancel_left₀ _ (W_pos _).ne'

def gram : Coeff →ₗ[ℝ] Coeff where
  toFun c i := ∫ v, psi i v * phys (column c) v
  map_add' c d := by
    ext i
    simp only [Pi.add_apply]
    rw [← integral_add (psi_int i (column c)) (psi_int i (column d))]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [phys_column,trial,polynomial,Pi.add_apply]
    ring
  map_smul' a c := by
    ext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [phys_column,trial,polynomial,Pi.smul_apply,smul_eq_mul]
    ring

theorem gram_injective : Function.Injective gram := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro c hc
  let H (v) := polynomial c v * phys (column c) v
  have hn (v) : 0 ≤ H v := by
    unfold H
    rw [phys_column,trial,← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (Real.smoothTransition.nonneg _)
  have hi (i) := (psi_int i (column c)).const_mul (c i)
  have he (v) : H v = ∑ i, c i * (psi i v * phys (column c) v) := by
    simp [H,polynomial,Fin.sum_univ_five,psi]
    ring
  have hint : Integrable H := by
    rw [funext he]
    exact integrable_finsetSum _ fun j _ => hi j
  have hz : (∫ v, H v) = 0 := by
    rw [funext he,integral_finsetSum _ fun j _ => hi j]
    have hj (i) : (∫ v, psi i v * phys (column c) v) = 0 := congrFun hc i
    simp only [integral_const_mul,hj,mul_zero,Finset.sum_const_zero]
  have h0 (v) : H v = 0 := by
    by_contra h
    exact hz.not_gt (integral_pos_of_integrable_nonneg_nonzero
      (by unfold H polynomial axial; fun_prop) hint hn h)
  have hp : (c 0,c 1,c 2,c 3,c 4) = (0 : Fredholm.Moments) := by
    apply Fredholm.polynomial_faithful_on_ball
    intro v hv
    have h := h0 v
    have ht : 1 ≤ 4 - ‖v‖^2 := by nlinarith [norm_nonneg v]
    simp only [H,phys_column,trial,Real.smoothTransition.one_of_one_le ht,mul_one] at h
    exact mul_self_eq_zero.mp h
  change (c 0,c 1,c 2,c 3,c 4) = ((0:ℝ),(0:ℝ),(0:ℝ),(0:ℝ),(0:ℝ)) at hp
  simp only [Prod.mk.injEq] at hp
  funext i
  fin_cases i <;> simp [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2]

theorem columns_exist : ∃ B : Columns, ∀ j,
    ContDiff ℝ ∞ (phys (B.col j)) ∧ HasCompactSupport (phys (B.col j)) := by
  have hs := LinearMap.surjective_of_injective gram_injective
  choose c hc using fun j : Fin 5 => hs (fun i => if i=j then 1 else 0)
  refine ⟨⟨fun j => column (c j),fun i j => congrFun (hc j) i⟩,fun j => ?_⟩
  change ContDiff ℝ ∞ (phys (column (c j))) ∧ HasCompactSupport (phys (column (c j)))
  rw [show phys (column (c j)) = trial (c j) from funext (phys_column _)]
  exact ⟨trial_smooth _,trial_support _⟩

end Shock
