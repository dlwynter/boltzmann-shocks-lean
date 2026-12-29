import Shock.Fredholm.Bridge
import Shock.Fredholm.CompactParametrix

/-! Algebraic index transfer and the effect of a scalar phase. -/
noncomputable section
open ContinuousLinearMap Topology
namespace Shock.Fredholm
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def residual (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) :=
  ContinuousLinearMap.id ℝ X + T.comp C

lemma residual_range (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) (x : X) :
    x ∈ (residual T C).range ↔ C x ∈ (residual C T).range := range_test T C x

def swapCoker (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) :
    (X ⧸ (residual T C).range) ≃ₗ[ℝ] (Z ⧸ (residual C T).range) := by
  let P := (residual T C).range.mapQ (residual C T).range C.toLinearMap
    (fun x hx => (residual_range T C x).mp hx)
  refine LinearEquiv.ofBijective P ⟨?_,?_⟩
  · intro x y he
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    rw [residual_range T C, map_sub]
    exact (Submodule.Quotient.eq _).mp he
  · intro z
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨Submodule.Quotient.mk (-T z),(Submodule.Quotient.eq _).mpr ?_⟩
    refine ⟨-z,?_⟩
    change -z + C (T (-z)) = C (-T z) - z
    rw [map_neg T]
    abel

def swapKernel (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) :
    (residual T C).ker ≃ₗ[ℝ] (residual C T).ker := by
  let P := (C.domRestrict (residual T C).ker).codRestrict (residual C T).ker (by
    intro x
    change C x.val + C (T (C x.val)) = 0
    rw [← map_add, show x.val + T (C x.val) = 0 from x.property, map_zero])
  refine LinearEquiv.ofBijective P.toLinearMap ⟨?_,?_⟩
  · intro x y he
    have hv : C x.val = C y.val := congrArg Subtype.val he
    have hx : x.val + T (C x.val) = 0 := x.property
    have hy : y.val + T (C y.val) = 0 := y.property
    rw [hv] at hx
    exact Subtype.ext (add_right_cancel (hx.trans hy.symm))
  · intro z
    have hz : z.val + C (T z.val) = 0 := z.property
    have he : C (-T z.val) = z.val := by rw [map_neg,← eq_neg_of_add_eq_zero_left hz]
    refine ⟨⟨-T z.val,?_⟩,Subtype.ext he⟩
    change -T z.val + T (C (-T z.val)) = 0
    rw [he,neg_add_cancel]

lemma swap_index (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) :
    (residual T C).index = (residual C T).index := by
  unfold LinearMap.index
  rw [(swapKernel T C).finrank_eq, (swapCoker T C).finrank_eq]

variable [CompleteSpace X] [CompleteSpace Z]

theorem fredholm_of_closed (B : X →L[ℝ] Z) (hc : IsClosed (B.range : Set Z))
    (hk : FiniteDimensional ℝ B.ker) (hq : FiniteDimensional ℝ (Z ⧸ B.range)) :
    B.IsFredholm := by
  refine ⟨?_,hc,hk,hq,Submodule.ClosedComplemented.of_finiteDimensional B.ker⟩
  have : CompleteSpace B.range := hc.completeSpace_coe
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact B.rangeRestrict.isQuotientMap (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩)

theorem swap_fredholm (T : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (h : (residual C T).IsFredholm) : (residual T C).IsFredholm := by
  have := h.finite_ker
  have := h.finite_coker
  apply fredholm_of_closed
  · rw [show ((residual T C).range : Set X) =
        C ⁻¹' ((residual C T).range : Set Z) from Set.ext (residual_range T C)]
    exact h.isClosed_range.preimage C.continuous
  · exact (swapKernel T C).symm.finiteDimensional
  · exact (swapCoker T C).symm.finiteDimensional

/-- Computation of the index when a single phase gives an isomorphism. -/
theorem index_one_of_border (B : X →L[ℝ] Z) (p : X →L[ℝ] ℝ)
    (hi : Function.Bijective (B.prod p)) : B.IsFredholm ∧ B.index = 1 := by
  obtain ⟨hs,hp⟩ := remove_border B p hi
  let e := LinearEquiv.ofBijective (p.domRestrict B.ker).toLinearMap hp
  have hk := e.symm.finiteDimensional
  have hr := LinearMap.range_eq_top.mpr (show Function.Surjective B.toLinearMap from hs)
  constructor
  · apply fredholm_of_closed _ _ hk
    · rw [hr]
      infer_instance
    · rw [hr]
      exact isClosed_univ
  · rw [LinearMap.index_of_surjective hs, e.finrank_eq,Module.finrank_self]
    simp

theorem scalar_projection (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] : (fst ℝ Z ℝ).IsFredholm ∧ (fst ℝ Z ℝ).index = 1 :=
  index_one_of_border (fst ℝ Z ℝ) (snd ℝ Z ℝ)
    (show Function.Bijective (fun z : Z × ℝ => (z.1,z.2)) from Function.bijective_id)

theorem border_iff (B : X →L[ℝ] Z) (p : X →L[ℝ] ℝ) :
    (B.prod p).IsFredholm ↔ B.IsFredholm :=
  (scalar_projection Z).1.comp_iff_right.symm

theorem border_index (B : X →L[ℝ] Z) (p : X →L[ℝ] ℝ) (h : B.IsFredholm) :
    (B.prod p).index = B.index - 1 := by
  have he := (scalar_projection Z).1.index_comp ((border_iff B p).mpr h)
  change B.index = (fst ℝ Z ℝ).index + (B.prod p).index at he
  rw [(scalar_projection Z).2] at he
  rw [he]
  abel

end Shock.Fredholm
