import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach

/-! Real-line graph of degenerate transport. The source and the unknown
can have different velocity norms. No invertibility of the transport
multiplier is needed, even for the uniqueness of the derivative. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

variable {S : Type*} [TopologicalSpace S]
variable {Y Z : Type*} [NormedAddCommGroup Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem point_le (f : C₀(S, Y)) (x : S) : ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

theorem sup_le {f : C₀(S, Y)} {C : ℝ} (hc : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) :
    ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f.toBCF) hc).mpr h

theorem eval_cont {T : Type*} [TopologicalSpace T] {f : T → C₀(S, Y)} {x : T → S}
    (hf : Continuous f) (hx : Continuous x) : Continuous (fun t => f t (x t)) :=
  (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp hf).eval hx

variable [NormedSpace ℝ Y]

def eval (x : S) : C₀(S, Y) →L[ℝ] Y where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := eval_cont continuous_id continuous_const

/-- Multiplication by a bounded norm-continuous operator field. -/
def mult (A : S →ᵇ (Y →L[ℝ] Z)) : C₀(S, Y) →L[ℝ] C₀(S, Z) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨⟨fun x => A x (f x), A.continuous.clm_apply f.continuous⟩,
          squeeze_zero_norm (fun x =>
            (A x).le_of_opNorm_le (A.norm_coe_le_norm x) (f x))
            (by simpa using (zero_at_infty f).norm.const_mul ‖A‖)⟩
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun x => map_add (A x) (f x) (g x)
      map_smul' := fun c f => ZeroAtInftyContinuousMap.ext fun x => map_smul (A x) c (f x) }
    ‖A‖ (fun f => sup_le (by positivity) fun x =>
      ((A x).le_of_opNorm_le (A.norm_coe_le_norm x) (f x)).trans
        (mul_le_mul_of_nonneg_left (point_le f x) (norm_nonneg _)))

@[simp] theorem mult_apply (A : S →ᵇ (Y →L[ℝ] Z)) (h : C₀(S,Y)) (x : S) :
    mult A h x = A x (h x) := rfl

def graph (a : Y →L[ℝ] Z) : Submodule ℝ (C₀(ℝ, Y) × C₀(ℝ, Z)) where
  carrier := {p | ∀ x, HasDerivAt (fun t => a (p.1 t)) (p.2 x) x}
  zero_mem' := by
    intro x
    simp only [Prod.fst_zero, Prod.snd_zero, ZeroAtInftyContinuousMap.zero_apply, map_zero]
    exact hasDerivAt_const _ _
  add_mem' := by
    intro p q hp hq x
    simp only [Prod.fst_add, Prod.snd_add, ZeroAtInftyContinuousMap.add_apply, map_add]
    exact (hp x).add (hq x)
  smul_mem' := by
    intro c p hp x
    simp only [Prod.smul_fst, Prod.smul_snd, ZeroAtInftyContinuousMap.smul_apply, map_smul]
    exact (hp x).const_smul c

variable (a : Y →L[ℝ] Z)
abbrev Domain := ↥(graph a)

def val : Domain a →L[ℝ] C₀(ℝ, Y) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph a).subtypeL

def grad : Domain a →L[ℝ] C₀(ℝ, Z) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (graph a).subtypeL

theorem val_le (h : Domain a) : ‖val a h‖ ≤ ‖h‖ := le_max_left _ _
theorem grad_le (h : Domain a) : ‖grad a h‖ ≤ ‖h‖ := le_max_right _ _

theorem graph_deriv (h : Domain a) (x : ℝ) :
    HasDerivAt (fun t => a (val a h t)) (grad a h x) x := h.property x

theorem val_injective : Function.Injective (val a) := by
  intro f g he
  refine Subtype.ext (Prod.ext he (ZeroAtInftyContinuousMap.ext fun x => ?_))
  have hf := graph_deriv a f x
  rw [he] at hf
  exact hf.unique (graph_deriv a g x)

/-- The graph operator for the transport equation with the sign convention
`(a h)' + A h`. -/
def line (A : ℝ →ᵇ (Y →L[ℝ] Z)) : Domain a →L[ℝ] C₀(ℝ, Z) :=
  grad a + (mult A).comp (val a)

@[simp] theorem line_apply (A : ℝ →ᵇ (Y →L[ℝ] Z)) (h : Domain a) (x : ℝ) :
    line a A h x = grad a h x + A x (val a h x) := rfl

def Entire (A : Y →L[ℝ] Z) (u : ℝ →ᵇ Y) : Prop :=
  ∀ x, HasDerivAt (fun t => a (u t)) (-A (u x)) x

variable [CompleteSpace Z]

theorem mem_graph_iff (p : C₀(ℝ,Y) × C₀(ℝ,Z)) :
    p ∈ graph a ↔ ∀ x y, a (p.1 y) - a (p.1 x) = ∫ t in x..y, p.2 t := by
  constructor
  · intro h x y
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h t) (p.2.continuous.intervalIntegrable _ _)).symm
  · intro h x
    have he : (fun t => a (p.1 t)) =
        fun t => (∫ s in (0 : ℝ)..t, p.2 s) + a (p.1 0) := by
      funext t
      rw [← h, sub_add_cancel]
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (p.2.continuous.intervalIntegrable _ _)
      p.2.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      p.2.continuous.continuousAt).add_const _

theorem graph_closed : IsClosed (graph a : Set (C₀(ℝ,Y) × C₀(ℝ,Z))) := by
  change IsClosed {p | p ∈ graph a}
  simp only [mem_graph_iff, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    ((a.continuous.comp (eval_cont continuous_fst continuous_const)).sub
      (a.continuous.comp (eval_cont continuous_fst continuous_const))) ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : C₀(ℝ,Y) × C₀(ℝ,Z) => ⇑p.2)
    (eval_cont (continuous_snd.comp continuous_fst) continuous_snd) _ _

instance domain_complete [CompleteSpace Y] : CompleteSpace (Domain a) :=
  (graph_closed a).isComplete.completeSpace_coe

end Shock.Fredholm
