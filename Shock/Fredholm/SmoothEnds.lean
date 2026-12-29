import Shock.Fredholm.PathEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth parameter dependence in the weighted velocity norm follows
from the equilibrium identity and invertibility of the moment gauge. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma halfSquare_smooth (B : X →L[ℝ] Endomorphism X) : ContDiff ℝ 2 (halfSquare B) :=
  contDiff_const.smul (B.contDiff.clm_apply contDiff_id)

lemma smooth_diagonal (B : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hd : ∀ x, B x x = (2:ℝ) • Q x) : ContDiff ℝ 2 Q := by
  rw [show Q = halfSquare B from funext (diagonal_half B Q hd)]
  exact halfSquare_smooth B

variable [CompleteSpace X]

lemma implicit_curve {A : X → X} {u : ℝ → X} {m : ℝ} {T : Endomorphism X}
    (hs : ContDiff ℝ 2 A) (hd : HasFDerivAt A T (u m)) (hi : T.IsInvertible)
    (hc : ContinuousAt u m) (ha : ContDiffAt ℝ 2 (A ∘ u) m) : ContDiffAt ℝ 2 u m := by
  obtain ⟨e,rfl⟩ := hi
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by simp
  have hh := hs.contDiffAt (x := u m)
  let d := hh.toOpenPartialHomeomorph A hd hn
  have he : u m ∈ d.source := hh.mem_toOpenPartialHomeomorph_source hd hn
  have hI : ContDiffAt ℝ 2 d.symm (A (u m)) := hh.to_localInverse hd hn
  apply (hI.comp m ha).congr_of_eventuallyEq
  filter_upwards [hc.eventually (d.open_source.mem_nhds he)] with y hy
  exact (d.left_inv hy).symm

lemma equilibrium_smooth (J : X →L[ℝ] Moments) (B : LiftTo X)
    (L : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hQ : ContDiff ℝ 2 Q) (hd : ∀ x, HasFDerivAt Q (L x) x)
    (u : ℝ → X) (hu : ∀ t, Q (u t) = 0) {m : ℝ} (hc : ContinuousAt u m)
    (hp : ContDiffAt ℝ 2 (fun t => J (u t)) m) (hi : (B.comp J - L (u m)).IsInvertible) :
    ContDiffAt ℝ 2 u m := by
  let A := fun x => B (J x) - Q x
  have hs : ContDiff ℝ 2 A := (B.contDiff.comp J.contDiff).sub hQ
  refine implicit_curve hs ((B.comp J).hasFDerivAt.sub (hd (u m))) hi hc ?_
  have he : A ∘ u = fun t => B (J (u t)) := by ext t; simp only [Function.comp_apply,A,hu,sub_zero]
  rw [he]
  exact B.contDiff.contDiffAt.comp m hp

end

lemma collision_smooth : ContDiff ℝ 2 collision :=
  smooth_diagonal (X := Velocity) L collision L_diag

lemma moments_smooth (g : ℝ → Gas) (p : ℝ → Moments) (hp : ContDiff ℝ 2 p) {m : ℝ}
    (he : ∀ᶠ t in 𝓝 m, momentsY (g t).M - momentsY sonic.M = (t-1) • p t) :
    ContDiffAt ℝ 2 (fun t => momentsY (g t).M) m := by
  have hs : ContDiff ℝ 2 (fun t : ℝ => (t-1) • p t + momentsY sonic.M) :=
    ((contDiff_id.sub contDiff_const).smul hp).add contDiff_const
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact sub_eq_iff_eq_add.mp ht

theorem left_smooth (m : ℝ) : ContDiffAt ℝ 2 (fun t => (upstream t).M) m := by
  have hp : ContDiff ℝ 2 leftSlope := by unfold leftSlope; fun_prop
  exact equilibrium_smooth (X := Velocity) momentsY (upstream m).liftMoments L collision
    collision_smooth collision_derivative _ (fun t => (upstream t).equilibrium)
    left_cont.continuousAt (moments_smooth upstream leftSlope hp (Eventually.of_forall left_moments))
    (upstream m).gauge_inv

theorem right_smooth {m : ℝ} (hm : 1 < m) :
    ContDiffAt ℝ 2 (fun t => (rightGas t).M) m := by
  have hp : ContDiff ℝ 2 rightSlope := by
    unfold rightSlope
    fun_prop (disch := intros; positivity)
  have ht := moments_smooth rightGas rightSlope hp
    (show ∀ᶠ t in 𝓝 m, _ from (lt_mem_nhds hm : ∀ᶠ t in 𝓝 m, 1 < t).mono fun t ht =>
      right_moments t ht)
  exact equilibrium_smooth (X := Velocity) momentsY (rightGas m).liftMoments L collision
    collision_smooth collision_derivative _ (fun t => (rightGas t).equilibrium)
    right_cont.continuousAt ht (rightGas m).gauge_inv

end Shock.Fredholm
