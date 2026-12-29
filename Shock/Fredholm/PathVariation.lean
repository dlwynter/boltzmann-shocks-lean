import Shock.Fredholm.Blend
import Shock.Fredholm.Triangle

/-! Continuous dependence of the graph operator on the entire path in
the spatial supremum norm. -/
noncomputable section
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def extendBilinear (B : X →L[ℝ] Endomorphism X) :
    BPath X →L[ℝ] Endomorphism (Decay X) :=
  LinearMap.mkContinuous
    { toFun := fun F => mult (onPaths B F)
      map_add' := fun F G => by
        apply ContinuousLinearMap.ext
        intro v
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change B (F x + G x) (v x) = B (F x) (v x) + B (G x) (v x)
        rw [map_add B]; rfl
      map_smul' := fun a F => by
        apply ContinuousLinearMap.ext
        intro v
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change B (a • F x) (v x) = a • B (F x) (v x)
        rw [map_smul B]; rfl }
    ‖B‖ (fun F => by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      refine sup_le (by positivity) fun x => ?_
      change ‖B (F x) (v x)‖ ≤ _
      exact (B.le_opNorm₂ _ _).trans (by
        gcongr
        · exact F.norm_coe_le_norm _
        · exact point_le _ _))

lemma weighted_norm {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (u v : X) :
    ‖(1-s) • u + s • v‖ ≤ ‖u‖ + ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  rw [norm_smul,Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

lemma weight_secant (k m x : ℝ) (u v z p q : X)
    (hu : (m-1) • p = u-z) (hv : (m-1) • q = v-z) :
    blend k u v x - z = (m-1) • ((1-step k x) • p + step k x • q) := by
  rw [blend_diff,← hu,← hv]
  module

lemma continuous_adjustment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} [TopologicalSpace ι] (V B : G →L[ℝ] X) {F : ι → Endomorphism X}
    (hc : Continuous F) : Continuous fun i => B - (F i).comp V :=
  continuous_const.sub (hc.clm_comp continuous_const)

lemma coefficient_difference {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (B : X →L[ℝ] Endomorphism X) (b : M →L[ℝ] X) (j : X →L[ℝ] M)
    (u v z w : X) :
    w + (b (j z) - B u z) - B (v-u) z = w + (b (j z) - B v z) := by
  rw [map_sub B,sub_apply]
  abel
end

def pathL : BVelocity →L[ℝ] PathOp := extendBilinear (X := Velocity) L

lemma pathL_apply (F : BVelocity) (h : KineticPath) (x : ℝ) :
    pathL F h x = L (F x) (h x) := rfl

def variation (F : BVelocity) : PathOp := pathL (F - fixed sonic.M)
lemma variation_apply (F : BVelocity) (h : KineticPath) (x : ℝ) :
    variation F h x = L (F x - sonic.M) (h x) := rfl

theorem kinetic_variation (b : Lifting) (F : BVelocity) :
    kinetic (shockField b F) = sonicLine b - (variation F).comp position := by
  apply ContinuousLinearMap.ext
  intro h
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact (coefficient_difference (X := Velocity) L b flux sonic.M (F x)
    (position h x) (derivative h x)).symm

theorem kinetic_cont (b : Lifting) :
    Continuous (fun F : BVelocity => kinetic (shockField b F)) := by
  simp only [kinetic_variation]
  have hv : Continuous variation := pathL.continuous.comp (continuous_id.sub continuous_const)
  exact continuous_adjustment (G := KineticDomain) (X := KineticPath) position (sonicLine b) hv

def referenceSize (m : ℝ) := ‖pathL‖ * (‖scaled upstream m‖ + ‖scaled rightGas m‖)

lemma reference_diff (k m x : ℝ) (hm : 1 < m) :
    reference k m x - sonic.M =
      (m-1) • ((1-step k x) • scaled upstream m + step k x • scaled rightGas m) :=
  weight_secant (X := Velocity) k m x _ _ _ _ _ (scaled_eq upstream hm) (scaled_eq rightGas hm)

theorem reference_small (k m : ℝ) (hm : 1 < m) :
    ‖variation (reference k m)‖ ≤ (m-1) * referenceSize m := by
  have hp := sub_pos.mpr hm
  have h : ‖reference k m - fixed sonic.M‖ ≤ (m-1)*(‖scaled upstream m‖ + ‖scaled rightGas m‖) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    change ‖reference k m x - sonic.M‖ ≤ _
    rw [reference_diff k m x hm,norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (weighted_norm (X := Velocity)
      (step_pos k x).le (step_lt k x).le _ _) hp.le
  refine (pathL.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_)
  unfold referenceSize
  ring

end Shock.Fredholm
