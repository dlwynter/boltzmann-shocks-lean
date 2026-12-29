-- Adapted from the supplied BGK/FredholmLevelChart.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.FredholmParameterReduction

/-! # Smooth local charts for the finite-dimensional reduction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A surjective Fredholm level has smooth local coordinates in its actual
finite-dimensional derivative kernel. This is a local chart of the level
equation, not an assumption of a pre-existing reduced manifold. -/
theorem exists_smooth_fredholm_level_chart {f : E → F} {a : E} {T : E →L[ℝ] F}
    (hc : ContDiffAt ℝ 2 f a) (hd : HasFDerivAt f T a)
    (hF : T.IsFredholm) (hs : Function.Surjective T) :
    ∃ e : OpenPartialHomeomorph E (F × T.ker),
      a ∈ e.source ∧ e a = (f a, 0) ∧ (∀ x, (e x).1 = f x) ∧
      ContDiffAt ℝ 2 e.symm (f a, 0) ∧
      (∀ x ∈ e.source, f x = f a ↔
        ∃ y : T.ker, (f a, y) ∈ e.target ∧ e.symm (f a, y) = x) := by
  let hf := hc.hasStrictFDerivAt' hd (by norm_num)
  let hk := hF.closedComplemented_ker
  let hr : T.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let φ : ImplicitFunctionData ℝ E F T.ker :=
    { leftFun := f
      leftDeriv := T
      rightFun := fun x => Classical.choose hk (x - a)
      rightDeriv := Classical.choose hk
      pt := a
      hasStrictFDerivAt_leftFun := hf
      hasStrictFDerivAt_rightFun :=
        (Classical.choose hk).hasStrictFDerivAt.comp a ((hasStrictFDerivAt_id a).sub_const a)
      range_leftDeriv := hr
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hk)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hk) }
  let e := φ.toOpenPartialHomeomorph
  have hea : e a = (f a, 0) := by
    change φ.toOpenPartialHomeomorph a = _
    rw [φ.toOpenPartialHomeomorph_apply]
    simp [φ]
  have hfste (x : E) : (e x).1 = f x := by
    exact congrArg Prod.fst (φ.toOpenPartialHomeomorph_apply x)
  have hc' := φ.contDiffAt_implicitFunction
    (show ContDiffAt ℝ 2 φ.leftFun φ.pt from hc)
    (show ContDiffAt ℝ 2 φ.rightFun φ.pt from
      (Classical.choose hk).contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const))
    (by norm_num)
  have hc'' : ContDiffAt ℝ 2 e.symm (f a, 0) := by
    have hfun : φ.implicitFunction.uncurry = e.symm :=
      funext fun p => φ.implicitFunction_apply
    have hpt : φ.prodFun φ.pt = (f a, 0) := by simp [φ]
    rwa [hfun, hpt] at hc'
  refine ⟨e, φ.pt_mem_toOpenPartialHomeomorph_source, hea, hfste, hc'', ?_⟩
  intro x hx
  constructor
  · intro heq
    refine ⟨(e x).2, ?_, ?_⟩
    · simpa only [← heq, ← hfste x, Prod.mk.eta] using e.map_source hx
    · simpa only [← heq, ← hfste x, Prod.mk.eta] using e.left_inv hx
  · rintro ⟨y, hy, rfl⟩
    rw [← hfste, e.right_inv hy]

end Shock.Fredholm.Continuation
