import Shock.Fredholm.ScalarInverse
import Shock.Fredholm.SonicInverse

/-! Splitting on the full line, including the graph regularity of the
scalar component. No division by the transport velocity is involved. -/
noncomputable section
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

abbrev PathOp := Endomorphism KineticPath
abbrev ScalarForm := KineticPath →L[ℝ] ScalarPath
abbrev ScalarLift := ScalarPath →L[ℝ] KineticPath

def excite (v : Velocity) : ScalarLift :=
  mult (Y := ℝ) (Z := Velocity)
    (frozen (Y := ℝ) (Z := Velocity) ((ContinuousLinearMap.id ℝ ℝ).smulRight v))
def readout (l : Functional Velocity) : ScalarForm :=
  mult (Y := Velocity) (Z := ℝ) (frozen (Y := Velocity) (Z := ℝ) l)

abbrev ac (b : Lifting) := readout (acoustic b)
abbrev amp (b : Lifting) := readout (amplitude b)
abbrev tangentPath := excite rStar
abbrev sourcePath := excite dStar

lemma excite_apply (v : Velocity) (y : ScalarPath) (x : ℝ) : excite v y x = y x • v := rfl
lemma ac_apply (b : Lifting) (f : KineticPath) (x : ℝ) : ac b f x = acoustic b (f x) := rfl
lemma amp_apply (b : Lifting) (f : KineticPath) (x : ℝ) : amp b f x = amplitude b (f x) := rfl

lemma ac_unit (b : Lifting) (y : ScalarPath) : ac b (sourcePath y) = y := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [ac_apply,excite_apply,map_smul (acoustic b),acoustic_unit,smul_eq_mul,mul_one]

lemma amp_unit (b : Lifting) (y : ScalarPath) : amp b (tangentPath y) = y := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [amp_apply,excite_apply,map_smul (amplitude b),amplitude_unit,smul_eq_mul,mul_one]

lemma phase_tangent (y : ScalarPath) : phase (tangentPath y) = y 0 := by
  change density (y 0 • rStar) = y 0
  rw [map_smul density,rStar_mass,smul_eq_mul,mul_one]

def fast (b : Lifting) : KineticPath →L[ℝ] KineticDomain :=
  (shiftedLine b).inverse.comp (ContinuousLinearMap.id ℝ _ - sourcePath.comp (ac b))

lemma fast_zero (b : Lifting) (y : ScalarPath) : fast b (sourcePath y) = 0 := by
  change (shiftedLine b).inverse (sourcePath y - sourcePath (ac b (sourcePath y))) = 0
  rw [ac_unit,sub_self,map_zero]

lemma fast_data (b : Lifting) (hb : ∀ q, moments (b q) = q) (f : KineticPath) :
    amp b (position (fast b f)) = 0 ∧ sonicLine b (fast b f) = f - sourcePath (ac b f) := by
  have he : shiftedLine b (fast b f) = f - sourcePath (ac b f) :=
    (shifted_inverse b hb).self_apply_inverse _
  have ht : TransversePath b (fast b f) := by
    apply transverse_shift b hb
    have hz : ac b (shiftedLine b (fast b f)) = 0 := by rw [he,map_sub,ac_unit,sub_self]
    intro x
    exact congrArg (fun g : ScalarPath => g x) hz
  exact ⟨ZeroAtInftyContinuousMap.ext ht,(transverse_line b ht).symm.trans he⟩

theorem pure_mode (b : Lifting) (y z : ScalarPath) (hy : ∀ x, HasDerivAt y (z x) x) :
    ∃ h : KineticDomain, position h = tangentPath y ∧ sonicLine b h = sourcePath z := by
  have hd : (tangentPath y,sourcePath z) ∈ domainSpace := by
    intro x
    change HasDerivAt (fun t => transport (y t • rStar)) (z x • dStar) x
    simp only [map_smul transport]
    exact (hy x).smul_const dStar
  refine ⟨⟨_,hd⟩,rfl,ZeroAtInftyContinuousMap.ext fun x => ?_⟩
  change z x • dStar + coefficient b sonic.M (y x • rStar) = z x • dStar
  rw [map_smul (coefficient b sonic.M),sonic_kernel,smul_zero,add_zero]

lemma amp_deriv (b : Lifting) (hb : ∀ q, moments (b q) = q) (h : KineticDomain) (x : ℝ) :
    HasDerivAt (amp b (position h)) (ac b (sonicLine b h) x) x := by
  change HasDerivAt _ (acoustic b (derivative h x + coefficient b sonic.M (position h x))) x
  rw [map_add (acoustic b),acoustic_null b hb,add_zero]
  exact amplitude_derivative b h x

theorem split_path (b : Lifting) (hb : ∀ q, moments (b q) = q) (h : KineticDomain) :
    position h = position (fast b (sonicLine b h)) + tangentPath (amp b (position h)) := by
  obtain ⟨u,hu,he⟩ := pure_mode b _ _ (amp_deriv b hb h)
  have ht : TransversePath b (h-u) := by
    have hz : amp b (position (h-u)) = 0 := by rw [map_sub position,hu,map_sub,amp_unit,sub_self]
    intro x
    exact congrArg (fun g : ScalarPath => g x) hz
  have hf : h-u = fast b (sonicLine b h) := by
    apply (shifted_inverse b hb).bijective.1
    rw [transverse_line b ht,map_sub (sonicLine b),he]
    exact ((shifted_inverse b hb).self_apply_inverse _).symm
  rw [← hf,map_sub position,hu,sub_add_cancel]

lemma split_phase (b : Lifting) (hb : ∀ q, moments (b q) = q) (h : KineticDomain) :
    phaseOnGraph h = phaseOnGraph (fast b (sonicLine b h)) + amp b (position h) 0 := by
  change phase (position h) = _
  refine (congrArg phase (split_path b hb h)).trans ?_
  rw [map_add phase,phase_tangent]
  rfl

end Shock.Fredholm
