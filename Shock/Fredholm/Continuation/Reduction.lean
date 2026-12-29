import Shock.Fredholm.Continuation.CompactPerturbation
import Shock.Fredholm.Continuation.ReducedCharts

/-! A common finite-dimensional reduction for a compact set of zeros
of a map whose **total** derivative has index one. The local kernels
may have different locations in the original Banach space. -/
noncomputable section
open Set Filter Topology
namespace Shock.Fredholm.Continuation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def IndexOne (f : E → F) (z : E) : Prop :=
  ContDiffAt ℝ 2 f z ∧ (fderiv ℝ f z).IsFredholm ∧ (fderiv ℝ f z).index = 1

theorem indexOne_open (f : E → F) : IsOpen {z | IndexOne f z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hc,hf,hi⟩
  have hd := hc.continuousAt_fderiv (by simp)
  filter_upwards [hc.eventually (by simp),hd.eventually hf.eventually_nhds,
    hd.eventually hf.eventually_nhds_index_eq] with y hy h₁ h₂
  exact ⟨hy,h₁,h₂.trans hi⟩

variable {f : E → F} (V : Submodule ℝ F) [FiniteDimensional ℝ V]
abbrev levelDeriv (f : E → F) (z : E) := V.mkQL.comp (fderiv ℝ f z)
def Level (f : E → F) := {x | V.mkQL (f x) = 0}

theorem reduced_deriv {z : E} (hz : IndexOne f z)
    (hv : (fderiv ℝ f z).range ⊔ V = ⊤) :
    (levelDeriv V f z).IsFredholm ∧ Function.Surjective (levelDeriv V f z) ∧
      Module.finrank ℝ (levelDeriv V f z).ker = Module.finrank ℝ V + 1 := by
  let : IsClosed (V : Set F) := V.closed_of_finiteDimensional
  have hV := V.isFredholm_mkQL (Submodule.ClosedComplemented.of_finiteDimensional V)
  have hs := quotient_comp_surjective_of_range_sup _ V hv
  refine ⟨hV.comp hz.2.1,hs,?_⟩
  have he := hV.index_comp hz.2.1
  rw [hz.2.2,Submodule.toLinearMap_mkQL,LinearMap.index_mkQ,
    LinearMap.index_of_surjective hs] at he
  exact_mod_cast he

lemma reduced_coordinates [IsClosed (V : Set F)] {z : E} (hz : IndexOne f z)
    (hv : (fderiv ℝ f z).range ⊔ V = ⊤) :
    ∃ e : OpenPartialHomeomorph E ((F ⧸ V) × (levelDeriv V f z).ker),
      z ∈ e.source ∧ e z = (V.mkQL (f z), 0) ∧ (∀ x, (e x).1 = V.mkQL (f x)) ∧
      ContDiffAt ℝ 2 e.symm (V.mkQL (f z), 0) := by
  obtain ⟨hF,hs,_⟩ := reduced_deriv V hz hv
  have hc : ContDiffAt ℝ 2 (fun y => V.mkQL (f y)) z := V.mkQL.contDiff.contDiffAt.comp z hz.1
  have hd := V.mkQL.hasFDerivAt.comp z (hz.1.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨e,he,he₁,he₂,he₃,_⟩ := exists_smooth_fredholm_level_chart hc hd hF hs
  exact ⟨e,he,he₁,he₂,he₃⟩

variable {N : Set E} (ho : IsOpen N) (hgood : ∀ x ∈ N, IndexOne f x)
    (hV : ∀ x ∈ N, (fderiv ℝ f x).range ⊔ V = ⊤)

include ho hgood hV

lemma compact_patch {z : E} (hz : z ∈ N) (hf : f z = 0) :
    ∃ U C : Set E, IsOpen U ∧ z ∈ U ∧ IsCompact C ∧
      C ⊆ N ∩ Level V f ∧ U ∩ Level V f ⊆ C := by
  let : IsClosed (V : Set F) := V.closed_of_finiteDimensional
  have hf' := hgood z hz
  have hv := hV z hz
  let := (reduced_deriv V hf' hv).1.finite_ker
  obtain ⟨e,he,hea,hef,_⟩ := reduced_coordinates V hf' hv
  have h := exists_compact_level_neighborhood (fun x => V.mkQL (f x)) e he hea hef ho hz
  simpa only [hf,map_zero,Level] using h

/-- The finite subcover keeps the compact container inside the prescribed neighborhood. -/
theorem compact_container {K : Set E} (hK : IsCompact K) (hKN : K ⊆ N)
    (hzero : ∀ z ∈ K, f z = 0) :
    ∃ U C : Set E, IsOpen U ∧ K ⊆ U ∧ U ⊆ N ∧ IsCompact C ∧
      C ⊆ N ∩ Level V f ∧ U ∩ Level V f ⊆ C := by
  classical
  have hlocal (z : K) := compact_patch V ho hgood hV (hKN z.property) (hzero z z.property)
  choose U C hUo hzU hC hCN hUC using hlocal
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hUo (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hzU ⟨z,hz⟩⟩)
  refine ⟨(⋃ z ∈ s, U z) ∩ N,⋃ z ∈ s, C z,(isOpen_biUnion fun z _ => hUo z).inter ho,
    fun z hz => ⟨hs hz,hKN hz⟩,inter_subset_right,s.isCompact_biUnion (fun z _ => hC z),?_,?_⟩
  · intro x hx
    obtain ⟨z,_,hxz⟩ := mem_iUnion₂.mp hx
    exact hCN z hxz
  · rintro x ⟨⟨hx,_⟩,hxzero⟩
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨z,hz,hUC z ⟨hxz,hxzero⟩⟩

lemma reduced_patch {z : E} (hz : z ∈ N) (hl : z ∈ Level V f) :
    ∃ g : (levelDeriv V f z).ker → E, ∃ D : Set (levelDeriv V f z).ker, ∃ U : Set E,
      IsOpen D ∧ IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 g D ∧
      (∀ k ∈ D, g k ∈ N ∧ g k ∈ Level V f) ∧ U ∩ Level V f ⊆ g '' D := by
  let : IsClosed (V : Set F) := V.closed_of_finiteDimensional
  obtain ⟨e,he,hea,hef,hc⟩ := reduced_coordinates V (hgood z hz) (hV z hz)
  obtain ⟨D,U,hD,_,hU,hu,hs,hm,ht⟩ :=
    exists_smooth_level_parameterization (fun x => V.mkQL (f x)) e he hea hef hc ho hz
  change V.mkQL (f z) = 0 at hl
  rw [hl] at hs hm ht
  exact ⟨_,D,U,hD,hU,hu,hs,hm,ht⟩

end Shock.Fredholm.Continuation
