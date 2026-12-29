import Shock.Fredholm.QuadraticSolve
import Shock.Fredholm.ResidualBound

/-! The signed stationary equation, conservation, and the exact quadratic
equation for a decaying perturbation of the joining path. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def includePath : Decay X →L[ℝ] BPath X where
  toFun x := x.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ZeroAtInftyContinuousMap.isometry_toBCF.continuous

omit [NormedSpace ℝ X] in
lemma add_ends {u v : X} {F : BPath X} (hu : Tendsto F atBot (𝓝 u))
    (hv : Tendsto F atTop (𝓝 v)) (h : Decay X) :
    Tendsto (F + h.toBCF : BPath X) atBot (𝓝 u) ∧
    Tendsto (F + h.toBCF : BPath X) atTop (𝓝 v) := by
  have ht := zero_at_infty h
  exact ⟨by simpa only [add_zero] using! hu.add (ht.mono_left atBot_le_cocompact),
    by simpa only [add_zero] using! hv.add (ht.mono_left atTop_le_cocompact)⟩

lemma quadratic_sum (B : X →L[ℝ] Endomorphism X) (Q : X → X)
    (he : ∀ x y, B x y = Q (x+y)-Q x-Q y)
    (u v d r g : X) (h : d + (g - B u v) = Q v - r) :
    Q u + r + d = Q (u+v) - g := by
  rw [he] at h
  rw [← sub_eq_zero] at h ⊢
  exact (show Q u + r + d - (Q (u+v) - g) = d + (g - (Q (u+v)-Q u-Q v)) - (Q v-r) by abel).trans h
end

def pathB : KineticPath →L[ℝ] PathOp := pathL.comp (includePath (X := Velocity))

lemma pathB_apply (h g : KineticPath) (x : ℝ) : pathB h g x = L (h x) (g x) := rfl

theorem pathB_symm (h g : KineticPath) : pathB h g = pathB g h :=
  ZeroAtInftyContinuousMap.ext fun x => L_symm (h x) (g x)

def pathQ := halfSquare pathB

lemma pathQ_apply (h : KineticPath) (x : ℝ) : pathQ h x = collision (h x) :=
  (diagonal_half (X := Velocity) L collision L_diag (h x)).symm

def stationary (F : BVelocity) : Prop :=
  ∀ x, HasDerivAt (fun t => transport (F t)) (collision (F x)) x

def centered (m : ℝ) (F : BVelocity) : Prop :=
  density (F 0) = (density (upstream m).M + density (rightGas m).M)/2

def signedShock (m : ℝ) (F : BVelocity) : Prop :=
  Tendsto F atBot (𝓝 (upstream m).M) ∧ Tendsto F atTop (𝓝 (rightGas m).M) ∧
    stationary F ∧ centered m F

def shock (m : ℝ) (F : BVelocity) : Prop :=
  signedShock m F ∧ ∀ x, Nonnegative (F x)

lemma stationary_flux {F : BVelocity} (hf : stationary F) {u : Velocity}
    (hu : Tendsto F atBot (𝓝 u)) (x : ℝ) : flux (F x) = flux u := by
  have hd (t : ℝ) : HasDerivAt (fun z => flux (F z)) 0 t := by
    have hh := clm_derivative (Y := Velocity) (Z := Moments) moments (hf t)
    rw [moments_collision] at hh
    exact hh
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((flux.continuous.tendsto u).comp hu) ?_
  exact Eventually.of_forall fun t => constant_of_zero_derivative hd x t

theorem corrected_stationary (b : Lifting) (hb : ∀ q, moments (b q) = q)
    (F : BVelocity) (j : Moments)
    (he : ∀ x, HasDerivAt (fun t => transport (F t))
      (collision (F x) - b (flux (F x) - j)) x) : stationary F := by
  let H := onPaths (X := Velocity) (Z := Moments) flux F - BoundedContinuousFunction.const ℝ j
  have hz (x : ℝ) : flux (F x) - j = 0 := by
    apply bounded_homogeneous H _ x
    intro t
    have hd := clm_derivative (Y := Velocity) (Z := Moments) moments (he t)
    rw [moments_sub,moments_collision,hb,zero_sub] at hd
    exact hd.sub_const j
  intro x
  have hh := he x
  rw [hz,map_zero,velocity_sub_zero] at hh
  exact hh

lemma kinetic_apply (b : Lifting) (F : BVelocity) (h : KineticDomain) (x : ℝ) :
    kinetic (shockField b F) h x = derivative h x +
      (b (flux (position h x)) - L (F x) (position h x)) := rfl

theorem perturb_stationary (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {k m : ℝ} (hk : 0 < k) (hm : 1 < m) (h : KineticDomain)
    (he : kinetic (shockField b (reference k m)) h =
      pathQ (position h) - joiningError k m hk) :
    stationary (reference k m + (position h).toBCF) := by
  apply corrected_stationary b hb _ (flux (upstream m).M)
  intro x
  have hd := (reference_deriv k m x).add (graph_deriv (Y := Velocity) (Z := Velocity) transport h x)
  change HasDerivAt (fun t => transport (reference k m t + position h t))
    (collision (reference k m x + position h x) -
      b (flux (reference k m x + position h x) - flux (upstream m).M)) x
  simp only [map_add transport,map_add flux,reference_flux k hm,add_sub_cancel_left]
  have ha := congrArg (fun f : KineticPath => f x) he
  rw [kinetic_apply,ZeroAtInftyContinuousMap.sub_apply,pathQ_apply,joiningError_apply] at ha
  have hz := quadratic_sum (X := Velocity) L collision L_expand _ _ _ _ _ ha
  rw [← hz]
  exact hd

theorem perturb_signed (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {k m : ℝ} (hk : 0 < k) (hm : 1 < m) (h : KineticDomain)
    (he : kinetic (shockField b (reference k m)) h =
      pathQ (position h) - joiningError k m hk) (hp : phaseOnGraph h = 0) :
    signedShock m (reference k m + (position h).toBCF) := by
  obtain ⟨hl,hr,_⟩ := reference_admissible hk m
  obtain ⟨hu,hv⟩ := add_ends (X := Velocity) hl hr (position h)
  refine ⟨hu,hv,perturb_stationary b hb hk hm h he,?_⟩
  change density (reference k m 0 + position h 0) = _
  change density (position h 0) = 0 at hp
  rw [map_add density,hp,add_zero,reference_phase]

end Shock.Fredholm
