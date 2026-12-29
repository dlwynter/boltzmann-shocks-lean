-- Adapted from the supplied BGK/ArcCutComponents.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.FiniteIntervalCuts
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! # Arc pieces after cutting at vertices

An open arc with a compact interval closure and no interior cut points is
a connected clopen component in the complement of the cuts. Its closure
meets the cut set in exactly its two endpoints.
-/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem closure_arc_interior {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) : closure (f '' Ioo a b) = f '' Icc a b := by
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have he := image_closure_of_isCompact (s := Ioo a b)
    (hcl.symm ▸ isCompact_Icc) (hcl.symm ▸ hf)
  rw [hcl] at he
  exact he.symm

theorem arc_interior_clopen_off_cuts {f : ℝ → X} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ho : IsOpen (f '' Ioo a b))
    {S : Set X} (ha : f a ∈ S) (hb : f b ∈ S)
    (hfree : f '' Ioo a b ⊆ Sᶜ) :
    IsClopen {x : (Sᶜ : Set X) | (x : X) ∈ f '' Ioo a b} := by
  have he : {x : (Sᶜ : Set X) | (x : X) ∈ f '' Ioo a b} =
      Subtype.val ⁻¹' (f '' Icc a b) := by
    ext x
    constructor
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, he⟩
    · rintro ⟨t, ht, hft⟩
      have hta : a ≠ t := by
        intro hat
        apply x.property
        rw [← hft, ← hat]
        exact ha
      have htb : t ≠ b := by
        intro htb
        apply x.property
        rw [← hft, htb]
        exact hb
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 hta, lt_of_le_of_ne ht.2 htb⟩, hft⟩
  refine ⟨?_, ho.preimage continuous_subtype_val⟩
  rw [he]
  exact ((isCompact_Icc.image_of_continuousOn hf).isClosed).preimage continuous_subtype_val

theorem arc_interior_connected_off_cuts {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {S : Set X} (hfree : f '' Ioo a b ⊆ Sᶜ) :
    IsConnected {x : (Sᶜ : Set X) | (x : X) ∈ f '' Ioo a b} := by
  have hi := (isConnected_Ioo hab).image f (hf.mono Ioo_subset_Icc_self)
  have he : Subtype.val '' {x : (Sᶜ : Set X) | (x : X) ∈ f '' Ioo a b} = f '' Ioo a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hfree hx⟩, hx, rfl⟩
  obtain ⟨x, hx⟩ := hi.nonempty
  refine ⟨⟨⟨x, hfree hx⟩, hx⟩, ?_⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [he]
  exact hi.2

theorem arc_closure_inter_cuts {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {S : Set X} (ha : f a ∈ S) (hb : f b ∈ S)
    (hfree : f '' Ioo a b ⊆ Sᶜ) :
    closure (f '' Ioo a b) ∩ S = {f a, f b} := by
  rw [closure_arc_interior hab hf]
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hS⟩
    by_cases hta : t = a
    · simp [hta]
    by_cases htb : t = b
    · simp [htb]
    exact (hfree ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩, rfl⟩ hS).elim
  · intro hx
    rcases mem_insert_iff.mp hx with rfl | hxb
    · exact ⟨⟨a, left_mem_Icc.mpr hab.le, rfl⟩, ha⟩
    · have he : x = f b := mem_singleton_iff.mp hxb
      subst x
      exact ⟨⟨b, right_mem_Icc.mpr hab.le, rfl⟩, hb⟩

end Shock.Fredholm.Continuation
