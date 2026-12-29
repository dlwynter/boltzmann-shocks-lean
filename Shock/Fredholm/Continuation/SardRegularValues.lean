-- Adapted from the supplied BGK/SardRegularValues.lean for Lean 4.34.1.
import Shock.Fredholm.TakensFormal.Sard

/-! # Common small regular values for finite-dimensional reduction charts

The imported Sard proof is supplied in the adjacent TakensFormal directory.
-/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set MeasureTheory Metric

/-- A countable collection of C² chart maps of relative dimension at most
one has arbitrarily small common regular values, including at all of the
chart preimages. The chart source dimensions may differ. -/
theorem exists_small_common_regular_value {ι : Type*} [Countable ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (f : ∀ i, E i → F) (U : ∀ i, Set (E i))
    (ho : ∀ i, IsOpen (U i)) (hf : ∀ i, ContDiffOn ℝ 2 (f i) (U i))
    (hd : ∀ i, Module.finrank ℝ (E i) ≤ Module.finrank ℝ F + 1)
    (μ : Measure F) [μ.IsAddHaarMeasure] {ε : ℝ} (hε : 0 < ε) :
    ∃ v : F, ‖v‖ < ε ∧ ∀ i x, x ∈ U i → f i x = v →
      Function.Surjective (fderiv ℝ (f i) x) := by
  classical
  let C : Set F := ⋃ i, f i '' (U i ∩ criticalSet (f i))
  have hC : μ C = 0 := by
    apply measure_iUnion_null
    intro i
    exact addHaar_image_inter_criticalSet_eq_zero_of_contDiffOn
      (r := 2) (by have := hd i; omega) (ho i) (hf i) μ
  have hn : ¬ ball (0 : F) ε ⊆ C := by
    intro h
    have hz := measure_mono_null h hC
    exact (ne_of_gt (measure_ball_pos μ (0 : F) hε)) hz
  obtain ⟨v, hv, hvC⟩ := Set.not_subset.mp hn
  refine ⟨v, by simpa using hv, ?_⟩
  intro i x hx he
  by_contra hns
  apply hvC
  exact mem_iUnion.mpr ⟨i, ⟨x, ⟨hx, hns⟩, he⟩⟩

end Shock.Fredholm.Continuation
