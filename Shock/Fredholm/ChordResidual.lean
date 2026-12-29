import Shock.Fredholm.ReferenceInverse

/-! The exact slow normalization and the residual of the joining path. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma diagonal_half (B : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hd : ∀ x, B x x = (2:ℝ) • Q x) (x : X) :
    Q x = (1/2:ℝ) • B x x := by rw [hd]; module

lemma homogeneous_two (B : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hd : ∀ x, B x x = (2:ℝ) • Q x) (x : X) (t : ℝ) :
    Q (t • x) = t^2 • Q x := by
  rw [diagonal_half B Q hd,diagonal_half B Q hd x,map_smul B,smul_apply,
    map_smul (B x)]
  module

lemma quadratic_chord (B : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hd : ∀ x, B x x = (2:ℝ) • Q x)
    (hc : ∀ x y, B x y = Q (x+y) - Q x - Q y) (u v : X)
    (hu : Q u = 0) (hv : Q v = 0) (t : ℝ) :
    Q (u + t • (v-u)) = (-(t*(1-t))) • Q (v-u) := by
  have he : B u (v-u) = -Q (v-u) := by rw [hc,add_sub_cancel,hu,hv,sub_zero,zero_sub]
  have hh := hc u (t • (v-u))
  rw [map_smul (B u),he,homogeneous_two B Q hd,hu,sub_zero] at hh
  rw [sub_eq_iff_eq_add.mp hh.symm]
  module

lemma residual_calc (A : X →L[ℝ] X) (u v q : X) (k x : ℝ) :
    HasDerivAt (fun t => A (u + step k t • v))
      ((-(step k x*(1-step k x))) • q +
        (step k x*(1-step k x)) • (k • A v + q)) x := by
  simp only [map_add A,map_smul A]
  convert ((step_deriv k x).smul_const (A v)).const_add (A u) using 1
  module
end

lemma L_expand (u v : Velocity) : L u v = collision (u+v) - collision u - collision v := rfl

lemma chord_collision (m : ℝ) : L (upstream m).M (chord m) = -collision (chord m) := by
  have he : (upstream m).M + chord m = (rightGas m).M :=
    add_sub_cancel (upstream m).M (rightGas m).M
  rw [L_expand,he,Gas.equilibrium,Gas.equilibrium,velocity_sub_zero,velocity_zero_sub]

lemma reference_collision (k m x : ℝ) : collision (reference k m x) =
    (-(step k x*(1-step k x))) • collision (chord m) := by
  rw [reference_apply]
  exact quadratic_chord (X := Velocity) L collision L_diag L_expand _ _
    (upstream m).equilibrium (rightGas m).equilibrium _

def chordDefect (k m : ℝ) : Velocity := k • transport (chord m) + collision (chord m)

theorem reference_deriv (k m x : ℝ) :
    HasDerivAt (fun t => transport (reference k m t))
      (collision (reference k m x) + (step k x*(1-step k x)) • chordDefect k m) x := by
  rw [reference_collision]
  simp only [reference_apply]
  exact residual_calc (X := Velocity) transport _ _ _ _ _

lemma slow_normalization (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {m : ℝ} (hm : 1 < m) (hp : 0 < amplitude b (chord m)) :
    slowRate b m * amplitude b (chord m) = -acoustic b (collision (chord m)) := by
  have hz : projected b sonic.M (chord m) = 0 := by
    rw [projected,acoustic_L b hb,chord_flux hm,pairing_zero,neg_zero,zero_div]
  have hu : projected b (upstream m).M (chord m) = -acoustic b (collision (chord m)) := by
    rw [projected,chord_collision,map_neg (acoustic b)]
  rw [slowRate,rateFactor,direction_eq,scaled,projected_scale,projected_smul,projected_sub,
    hu,hz,sub_zero,map_smul (amplitude b),smul_eq_mul]
  have := sub_pos.mpr hm
  field_simp

theorem chord_cancel (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {m : ℝ} (hm : 1 < m) (hp : 0 < amplitude b (chord m)) :
    acoustic b (chordDefect (slowRate b m) m) = 0 := by
  rw [chordDefect,map_add (acoustic b),map_smul (acoustic b),smul_eq_mul,add_eq_zero_iff_eq_neg]
  exact slow_normalization b hb hm hp

def pulse (k : ℝ) (hk : 0 < k) : ScalarPath :=
  ⟨⟨fun t => step k t * (1-step k t),
     (step_cont k).mul (continuous_const.sub (step_cont k))⟩,by
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    constructor
    · simpa using! (step_left hk).mul ((step_left hk).const_sub 1)
    · simpa using! (step_right hk).mul ((step_right hk).const_sub 1)⟩

def joiningError (k m : ℝ) (hk : 0 < k) : KineticPath := excite (chordDefect k m) (pulse k hk)

lemma joiningError_apply (k m : ℝ) (hk : 0 < k) (x : ℝ) :
    joiningError k m hk x = (step k x * (1-step k x)) • chordDefect k m := rfl

lemma joiningError_norm (k m : ℝ) (hk : 0 < k) :
    ‖joiningError k m hk‖ ≤ ‖chordDefect k m‖ := by
  refine sup_le (Y := Velocity) (norm_nonneg (chordDefect k m)) fun x => ?_
  have hs := step_pos k x
  have he := step_lt k x
  rw [joiningError_apply,norm_smul,Real.norm_of_nonneg (mul_nonneg hs.le (sub_nonneg.mpr he.le))]
  exact mul_le_of_le_one_left (norm_nonneg (chordDefect k m))
    ((mul_le_of_le_one_right hs.le (sub_le_self _ hs.le)).trans he.le)

theorem joiningError_cancel (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {m : ℝ} (hm : 1 < m) (hp : 0 < amplitude b (chord m)) (hk : 0 < slowRate b m) :
    ac b (joiningError (slowRate b m) m hk) = 0 := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [ac_apply,joiningError_apply,map_smul (acoustic b),chord_cancel b hb hm hp,smul_zero]
  rfl

end Shock.Fredholm
