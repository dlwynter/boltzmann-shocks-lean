-- Adapted from the supplied BGK/FredholmParameterReduction.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.FredholmQuotientReduction
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The parameter direction in finite-dimensional Fredholm reduction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isFredholm_snd_real : (ContinuousLinearMap.snd ℝ ℝ E).IsFredholm := by
  convert (scalar_projection E).1.comp (ContinuousLinearEquiv.prodComm ℝ ℝ E).isFredholm using 1
  rfl

theorem index_snd_real : (ContinuousLinearMap.snd ℝ ℝ E).index = 1 := by
  rw [LinearMap.index_of_surjective (show Function.Surjective
    (ContinuousLinearMap.snd ℝ ℝ E) from fun y => ⟨(0, y), rfl⟩)]
  change (Module.finrank ℝ (LinearMap.snd ℝ ℝ E).ker : ℤ) = 1
  rw [LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  simp

theorem isFredholm_inr_real : (ContinuousLinearMap.inr ℝ ℝ E).IsFredholm := by
  apply (isFredholm_snd_real (E := E)).comp_iff_right.mp
  simpa using (ContinuousLinearEquiv.refl ℝ E).isFredholm

theorem index_inr_real : (ContinuousLinearMap.inr ℝ ℝ E).index = -1 := by
  have h := (isFredholm_snd_real (E := E)).index_comp (isFredholm_inr_real (E := E))
  have hzero : ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (ContinuousLinearMap.inr ℝ ℝ E)).index = 0 := by
    exact LinearMap.index_of_bijective Function.bijective_id
  rw [hzero, index_snd_real] at h
  omega

/-- Adding a genuine parameter to a surjective Fredholm fibre derivative
adds exactly one to the dimension of the kernel. -/
theorem parameter_reduction_fredholm_dimension (T : (ℝ × E) →L[ℝ] F)
    (hFred : (T.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsFredholm)
    (hs : Function.Surjective (T.comp (ContinuousLinearMap.inr ℝ ℝ E))) :
    T.IsFredholm ∧ Function.Surjective T ∧
      Module.finrank ℝ T.ker =
        Module.finrank ℝ (T.comp (ContinuousLinearMap.inr ℝ ℝ E)).ker + 1 := by
  have hT := (isFredholm_inr_real (E := E)).comp_iff_left.mp hFred
  have hsurj : Function.Surjective T := by
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨(0, x), hx⟩
  refine ⟨hT, hsurj, ?_⟩
  have he := hT.index_comp (isFredholm_inr_real (E := E))
  rw [index_inr_real, LinearMap.index_of_surjective hs,
    LinearMap.index_of_surjective hsurj] at he
  omega

end Shock.Fredholm.Continuation
