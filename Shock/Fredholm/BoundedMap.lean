import Shock.Fredholm.SmoothEnds
import Shock.Fredholm.StartingSolution

/-! The actual bounded residual on the common decaying path space.
A fixed-width logistic path can replace the finite cutoff: all end
differences decay, and its residual is a decaying pulse. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def blendL (k : ℝ) : (X × X) →L[ℝ] BPath X where
  toFun p := blend k p.1 p.2
  map_add' p q := by
    apply BoundedContinuousFunction.ext
    intro x
    change blend k (p.1+q.1) (p.2+q.2) x = blend k p.1 p.2 x + blend k q.1 q.2 x
    simp only [blend_apply,smul_add]
    abel
  map_smul' t p := by
    apply BoundedContinuousFunction.ext
    intro x
    change blend k (t • p.1) (t • p.2) x = t • blend k p.1 p.2 x
    rw [blend_apply,blend_apply]
    module
  cont := blend_cont k continuous_fst continuous_snd

def pulseL (y : ScalarPath) : X →L[ℝ] Decay X :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨⟨fun x => y x • v, y.continuous.smul continuous_const⟩,
        by simpa using! (zero_at_infty y).smul (tendsto_const_nhds (x := v))⟩
      map_add' := fun u v => ZeroAtInftyContinuousMap.ext fun x => smul_add (y x) u v
      map_smul' := fun t u => ZeroAtInftyContinuousMap.ext fun x => smul_comm (y x) t u }
    ‖y‖ fun v => sup_le (by positivity) fun x =>
      (norm_smul_le (y x) v).trans (mul_le_mul_of_nonneg_right (point_le y x) (norm_nonneg _))

lemma gauge_difference (B : X →L[ℝ] Endomorphism X) (A : Endomorphism X)
    (u z w : X) : (A w - B u w) - w =
      (A w - B z w) - w - B (u-z) w := by
  rw [map_sub B,sub_apply]
  abel

lemma gauge_increment (B : X →L[ℝ] Endomorphism X) (A : Endomorphism X)
    (u z w : X) : (A w - B (u+z) w) - w =
      (A w - B u w) - w - B z w := by
  rw [map_add B,add_apply]
  abel
end

abbrev State := ℝ × KineticPath
abbrev Target := KineticPath × ℝ
abbrev basePath (m : ℝ) := reference 1 m
abbrev baseError (m : ℝ) := joiningError 1 m zero_lt_one

lemma clm_smooth_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) : ContDiffAt ℝ 2 (fun r => A (u r)) t :=
  A.contDiff.contDiffAt.comp t hu

theorem basePath_smooth {m : ℝ} (hm : 1 < m) : ContDiffAt ℝ 2 basePath m := by
  have he : basePath = fun t => blendL (X := Velocity) 1 ((upstream t).M, (rightGas t).M) := by
    funext t
    rfl
  rw [he]
  exact clm_smooth_comp (X := Velocity × Velocity) (Y := BVelocity) (blendL 1)
    ((left_smooth m).prodMk (right_smooth hm))

lemma smooth_defect_algebra {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Endomorphism X) (Q : X → X) (hq : ContDiff ℝ 2 Q)
    (u v : ℝ → X) {t : ℝ} (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    ContDiffAt ℝ 2 (fun r => (1:ℝ) • A (v r - u r) + Q (v r - u r)) t := by
  have hh : ContDiffAt ℝ 2 (fun r => v r - u r) t := hv.sub hu
  exact (contDiffAt_const.smul (clm_smooth_comp A hh)).add (hq.contDiffAt.comp t hh)

lemma chordDefect_smooth {m : ℝ} (hm : 1 < m) : ContDiffAt ℝ 2 (chordDefect 1) m := by
  have h := smooth_defect_algebra (X := Velocity) transport collision collision_smooth
    (fun t => (upstream t).M) (fun t => (rightGas t).M) (left_smooth m) (right_smooth hm)
  exact h

lemma baseError_eq : baseError = fun t => pulseL (X := Velocity) (pulse 1 zero_lt_one) (chordDefect 1 t) := by
  funext t
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rfl

theorem baseError_smooth {m : ℝ} (hm : 1 < m) : ContDiffAt ℝ 2 baseError m := by
  rw [baseError_eq]
  exact clm_smooth_comp (X := Velocity) (Y := KineticPath) (pulseL (pulse 1 zero_lt_one)) (chordDefect_smooth hm)

def reconstruct (z : State) : BVelocity := basePath z.1 + z.2.toBCF
def freePath : PathOp := position.comp freeGraph.inverse
def baseCorrection (b : Lifting) (m : ℝ) := correction (shockField b (basePath m))
def Phi (b : Lifting) (z : State) : Target :=
  (z.2 + freePath (baseCorrection b z.1 z.2 + baseError z.1 - pathQ z.2),phase z.2)

lemma baseCorrection_eq (b : Lifting) (m : ℝ) :
    baseCorrection b m = correction (shockField b (fixed sonic.M)) - variation (basePath m) := by
  apply ContinuousLinearMap.ext
  intro h
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact gauge_difference (X := Velocity) L (restoreFlux b) (basePath m x) sonic.M (h x)

lemma correction_shift (b : Lifting) (z : State) :
    correction (shockField b (reconstruct z)) = baseCorrection b z.1 - pathB z.2 := by
  apply ContinuousLinearMap.ext
  intro h
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact gauge_increment (X := Velocity) L (restoreFlux b) (basePath z.1 x) (z.2 x) (h x)

lemma reconstruct_cont {z : State} (hm : 1 < z.1) : ContinuousAt reconstruct z :=
  ((basePath_smooth hm).continuousAt.comp continuousAt_fst).add
    ((includePath (X := Velocity)).continuous.continuousAt.comp continuousAt_snd)

lemma baseCorrection_smooth (b : Lifting) {m : ℝ} (hm : 1 < m) :
    ContDiffAt ℝ 2 (baseCorrection b) m := by
  change ContDiffAt ℝ 2 (fun t => baseCorrection b t) m
  simp only [baseCorrection_eq]
  exact contDiffAt_const.sub (pathL.contDiff.contDiffAt.comp m
    ((basePath_smooth hm).sub contDiffAt_const))

theorem Phi_smooth (b : Lifting) {z : State} (hm : 1 < z.1) :
    ContDiffAt ℝ 2 (Phi b) z := by
  have hc := (baseCorrection_smooth b hm).comp z contDiffAt_fst
  have he := (baseError_smooth hm).comp z contDiffAt_fst
  have hq : ContDiff ℝ 2 pathQ := halfSquare_smooth pathB
  have hv := ((hc.clm_apply contDiffAt_snd).add he).sub (hq.contDiffAt.comp z contDiffAt_snd)
  exact (contDiffAt_snd.add (freePath.contDiff.contDiffAt.comp z hv)).prodMk
    (phase.contDiff.contDiffAt.comp z contDiffAt_snd)

end Shock.Fredholm
