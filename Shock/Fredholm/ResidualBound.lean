import Shock.Fredholm.ChordResidual

/-! The residual is quadratic in the Mach excess in the full source norm. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma lim_collision {u : ℝ → Velocity} {v : Velocity} (h : Tendsto u weakMach (𝓝 v)) :
    Tendsto (fun m => collision (u m)) weakMach (𝓝 (collision v)) :=
  (collision_derivative v).continuousAt.tendsto.comp h

def normalizedError (b : Lifting) (m : ℝ) :=
  rateFactor b m • transport (direction m) + collision (direction m)

lemma scale_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Endomorphism X) (B : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hd : ∀ x, B x x = (2:ℝ) • Q x) (u : X) (s c : ℝ) :
    (s*c) • A (s • u) + Q (s • u) = s^2 • (c • A u + Q u) := by
  rw [map_smul A,homogeneous_two B Q hd]
  module

theorem chordDefect_eq (b : Lifting) {m : ℝ} (hm : 1 < m) :
    chordDefect (slowRate b m) m = (m-1)^2 • normalizedError b m := by
  rw [chordDefect,← chord_eq hm]
  have hs := scale_residual (X := Velocity) transport L collision L_diag (direction m) (m-1) (rateFactor b m)
  exact hs

lemma limit_bound {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {x : X}
    (hf : Tendsto f weakMach (𝓝 x)) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in weakMach, ‖f m‖ ≤ C :=
  ⟨‖x‖+1,by positivity,hf.norm.eventually (ge_mem_nhds (by linarith))⟩

theorem joiningError_bound (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in weakMach, ∀ hk : 0 < slowRate b m,
      ‖joiningError (slowRate b m) m hk‖ ≤ C*(m-1)^2 := by
  have hd := ((transport.continuous.tendsto _).comp direction_limit)
  have hn := lim_add (X := Velocity)
    (lim_scale (X := Velocity) (rateFactor_limit b hb) hd) (lim_collision direction_limit)
  obtain ⟨C,hc,he⟩ := limit_bound (X := Velocity) (f := normalizedError b) hn
  refine ⟨C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with m hm hh
  intro hk
  refine (joiningError_norm _ _ hk).trans ?_
  rw [chordDefect_eq b hm,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm C]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

lemma weakReference_close (b : Lifting) :
    Tendsto (weakReference b) weakMach (𝓝 (fixed sonic.M)) := by
  have he := weak_parameter.mul ((lim_norm (X := Velocity) scaled_left).add
    (lim_norm (X := Velocity) scaled_right))
  rw [zero_mul] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hp : 0 < m-1 := sub_pos.mpr hm
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖reference (slowRate b m) m x - sonic.M‖ ≤ _
  rw [reference_diff _ _ _ hm,norm_smul,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left (weighted_norm (X := Velocity)
    (step_pos _ x).le (step_lt _ x).le _ _) hp.le

end Shock.Fredholm
