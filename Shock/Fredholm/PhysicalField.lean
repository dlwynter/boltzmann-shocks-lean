import Shock.Fredholm.Multipliers
import Shock.Fredholm.Lift

/-! Realization of comparison operators with one common cutoff. -/
noncomputable section
open Filter Topology Set
open HardSpheres (V E W frequency8 linearPart)
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

abbrev fixed (f : Velocity) : BVelocity := BoundedContinuousFunction.const ℝ f
abbrev frozenOp (A : VelocityOp) : KineticField := frozen (Y := Velocity) (Z := Velocity) A

def onPaths {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (F : BPath X) : BPath Z :=
  P.compLeftContinuousBounded ℝ F

def fieldOf (F : BVelocity) (D : KineticField) : KineticField :=
  D - onPaths (X := Velocity) (Z := VelocityOp) L F

def compareField (R : ℝ) (F : BVelocity) (D : KineticField) : KineticField :=
  let ν := onPaths (X := Velocity) (Z := VelocityOp) lossField F
  ν + onPaths (X := VelocityOp) (Z := VelocityOp)
    (ContinuousLinearMap.compL ℝ Velocity Velocity Velocity (highCut R).op) (fieldOf F D - ν)

lemma compare_source (R : ℝ) (F : BVelocity) (D : KineticField) (x : ℝ) (h : Velocity) (v : V) :
    source (compareField R F D x h) v =
    frequency8 (physical (F x)) v * physical h v - (highCut R).φ v *
      (linearPart (physical (F x)) (physical h) v + source ((-D x) h) v) := by
  change source (lossField (F x) h + (highCut R).op
    (D x h - L (F x) h - lossField (F x) h)) v = _
  have hn : source ((-D x) h) v = -source (D x h) v := neg_div _ _
  rw [source_add,Multiplier.source_op,source_sub,source_sub,lossField_apply,source_L,hn]
  ring

theorem comparison_inverse {K H : Set Velocity} (hk : IsCompact K)
    (ha : ∀ f ∈ K, Active f) (hh : IsCompact H) :
    ∃ R > 0, ∀ F : BVelocity, (∀ x, F x ∈ K) → ∀ D : KineticField,
      (∀ x h, ‖h‖ ≤ 1 → (-D x) h ∈ H) → (kinetic (compareField R F D)).IsInvertible := by
  obtain ⟨R,hr,hi⟩ := high_inverse hk ha hh
  exact ⟨R,hr,fun F hF D hD => hi F hF (fun x => -D x) hD (highCut R).φ
    (highCut R).bound (highCut_zero R) (compareField R F D) (compare_source R F D)⟩

def restoreFlux (b : Lifting) : VelocityOp := b.comp flux
def shockField (b : Lifting) (F : BVelocity) := fieldOf F (frozenOp (restoreFlux b))

theorem shockField_apply (b : Lifting) (F : BVelocity) (t : ℝ) :
    shockField b F t = coefficient b (F t) := rfl

lemma shockField_limit (b : Lifting) {F : BVelocity} {f : Velocity} {l : Filter ℝ}
    (hf : Tendsto F l (𝓝 f)) : Tendsto (shockField b F) l (𝓝 (coefficient b f)) :=
  (tendsto_const_nhds (x := restoreFlux b)).sub (L.continuous.continuousAt.tendsto.comp hf)

lemma compact_factor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : LiftTo X) (J : X →L[ℝ] Moments) :
    ∃ H : Set X, IsCompact H ∧ ∀ h : X, ‖h‖ ≤ 1 → -b (J h) ∈ H := by
  refine ⟨_,(isCompact_closedBall (0 : Moments) ‖J‖).image (-b).continuous,fun h hh => ?_⟩
  refine ⟨J h,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (J.le_opNorm h).trans (mul_le_of_le_one_right (norm_nonneg J) hh)

lemma correction_compact (b : Lifting) :
    ∃ H : Set Velocity, IsCompact H ∧ ∀ h : Velocity, ‖h‖ ≤ 1 → (-restoreFlux b) h ∈ H :=
  compact_factor (X := Velocity) b flux

theorem active_of_density {f : Velocity} (hn : Nonnegative f) (hp : 0 < density f) : Active f := by
  refine ⟨hn,?_⟩
  by_contra! hh
  have hz : physical f = fun _ => 0 := funext fun v => le_antisymm (hh v) (hn v)
  rw [density_apply,hz,MeasureTheory.integral_zero] at hp
  exact (lt_irrefl _ hp)

lemma compact_ends {F : BVelocity} {f g : Velocity} (hm : Tendsto F atBot (𝓝 f))
    (hp : Tendsto F atTop (𝓝 g)) (hf : Active f) (hg : Active g) (ha : ∀ x, Active (F x)) :
    ∃ K : Set Velocity, IsCompact K ∧ (∀ k ∈ K, Active k) ∧
      f ∈ K ∧ g ∈ K ∧ ∀ x, F x ∈ K := by
  have ht : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have h₁ := (hm.comp (tendsto_neg_atTop_atBot.comp ht)).isCompact_insert_range_of_cocompact
    (F.continuous.comp continuous_norm.neg)
  have h₂ := (hp.comp ht).isCompact_insert_range_of_cocompact (F.continuous.comp continuous_norm)
  refine ⟨_,h₁.union h₂,?_,Or.inl (mem_insert _ _),Or.inr (mem_insert _ _),?_⟩
  · rintro k ((rfl|⟨x,rfl⟩)|(rfl|⟨x,rfl⟩))
    · exact hf
    · exact ha _
    · exact hg
    · exact ha _
  intro x
  rcases le_total x 0 with hx|hx
  · exact Or.inl (Or.inr ⟨x,by simp [abs_of_nonpos hx]⟩)
  exact Or.inr (Or.inr ⟨x,by simp [abs_of_nonneg hx]⟩)

end Shock.Fredholm
