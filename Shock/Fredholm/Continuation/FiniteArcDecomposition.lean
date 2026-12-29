-- Adapted from the supplied BGK/FiniteArcDecomposition.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.ArcFiniteCuts

/-! # Finite arc decomposition of a compact interval atlas

The vertices are actual endpoints of finitely many embedded interval charts.
The resulting open edges are components of the complement of the vertices.
-/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set Topology

variable (X : Type*) [TopologicalSpace X] [T2Space X]

structure CompactIntervalArc where
  map : ℝ → X
  left : ℝ
  right : ℝ
  lt : left < right
  continuous : ContinuousOn map (Icc left right)
  injective : InjOn map (Icc left right)
  open_interior : IsOpen (map '' Ioo left right)

variable {X}

namespace CompactIntervalArc

def openRange (c : CompactIntervalArc X) : Set X := c.map '' Ioo c.left c.right
def closedRange (c : CompactIntervalArc X) : Set X := c.map '' Icc c.left c.right

theorem closure_openRange (c : CompactIntervalArc X) : closure c.openRange = c.closedRange :=
  closure_arc_interior c.lt c.continuous

theorem openRange_nonempty (c : CompactIntervalArc X) : c.openRange.Nonempty :=
  (nonempty_Ioo.mpr c.lt).image c.map

theorem endpoints_ne (c : CompactIntervalArc X) : c.map c.left ≠ c.map c.right := by
  intro h
  exact c.lt.ne (c.injective (left_mem_Icc.mpr c.lt.le) (right_mem_Icc.mpr c.lt.le) h)

def restrict (c : CompactIntervalArc X) (u v : ℝ)
    (hu : c.left ≤ u) (huv : u < v) (hv : v ≤ c.right) : CompactIntervalArc X where
  map := c.map
  left := u
  right := v
  lt := huv
  continuous := c.continuous.mono (Icc_subset_Icc hu hv)
  injective := c.injective.mono (Icc_subset_Icc hu hv)
  open_interior := isOpen_arc_subinterval c.continuous c.injective c.open_interior hu hv

end CompactIntervalArc

def IsCutArc (S e : Set X) : Prop :=
  ∃ c : CompactIntervalArc X, e = c.openRange ∧
    c.map c.left ∈ S ∧ c.map c.right ∈ S ∧ e ⊆ Sᶜ

namespace IsCutArc

theorem subset_compl {S e : Set X} (h : IsCutArc S e) : e ⊆ Sᶜ := by
  obtain ⟨c, rfl, _, _, hf⟩ := h
  exact hf

theorem nonempty {S e : Set X} (h : IsCutArc S e) : e.Nonempty := by
  obtain ⟨c, rfl, _⟩ := h
  exact c.openRange_nonempty

theorem connected {S e : Set X} (h : IsCutArc S e) :
    IsConnected (Subtype.val ⁻¹' e : Set (Sᶜ : Set X)) := by
  obtain ⟨c, rfl, _, _, hf⟩ := h
  exact arc_interior_connected_off_cuts c.lt c.continuous hf

theorem clopen {S e : Set X} (h : IsCutArc S e) :
    IsClopen (Subtype.val ⁻¹' e : Set (Sᶜ : Set X)) := by
  obtain ⟨c, rfl, ha, hb, hf⟩ := h
  exact arc_interior_clopen_off_cuts c.continuous c.open_interior ha hb hf

theorem eq_of_inter {S e d : Set X} (he : IsCutArc S e) (hd : IsCutArc S d)
    (hi : (e ∩ d).Nonempty) : e = d := by
  obtain ⟨x, hxe, hxd⟩ := hi
  have hx : x ∈ Sᶜ := he.subset_compl hxe
  have hce := connected_clopen_eq_component he.connected he.clopen (x := ⟨x, hx⟩) hxe
  have hcd := connected_clopen_eq_component hd.connected hd.clopen (x := ⟨x, hx⟩) hxd
  have hpre := hce.trans hcd.symm
  ext y
  by_cases hy : y ∈ Sᶜ
  · exact Set.ext_iff.mp hpre ⟨y, hy⟩
  · exact iff_of_false (fun h => hy (he.subset_compl h)) (fun h => hy (hd.subset_compl h))

theorem boundary_pair {S e : Set X} (h : IsCutArc S e) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ closure e ∩ S = {u, v} := by
  obtain ⟨c, rfl, ha, hb, hf⟩ := h
  exact ⟨c.map c.left, ha, c.map c.right, hb, c.endpoints_ne,
    arc_closure_inter_cuts c.lt c.continuous ha hb hf⟩

end IsCutArc

theorem CompactIntervalArc.exists_cut_edges (c : CompactIntervalArc X)
    {S : Set X} (hS : S.Finite) (ha : c.map c.left ∈ S) (hb : c.map c.right ∈ S) :
    ∃ E : Finset (Set X), (∀ e ∈ E, IsCutArc S e) ∧
      c.closedRange \ S = ⋃ e ∈ E, e := by
  classical
  obtain ⟨gaps, hg, hcover⟩ := exists_finite_arc_cut_gaps c.injective hS ha hb c.lt
  refine ⟨gaps.image (fun p => c.map '' Ioo p.1 p.2), ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl, hlt, hr, hpl, hpr, hfree⟩ := hg p hp
    exact ⟨c.restrict p.1 p.2 hl hlt hr, rfl, hpl, hpr, hfree⟩
  · rw [closedRange, hcover]
    ext x
    simp only [mem_iUnion, Finset.mem_image]
    aesop

/-- A finite closed-arc cover, cut at all its endpoints, has a finite set of
open edges. Every edge has exactly two distinct boundary vertices. -/
theorem exists_finite_arc_decomposition (A : Finset (CompactIntervalArc X))
    (hcover : ∀ x : X, ∃ c ∈ A, x ∈ c.closedRange) :
    ∃ S : Set X, S.Finite ∧
      (∀ c ∈ A, c.map c.left ∈ S ∧ c.map c.right ∈ S) ∧
      ∃ E : Finset (Set X), (∀ e ∈ E, IsCutArc S e) ∧ Sᶜ = ⋃ e ∈ E, e := by
  classical
  let vertices := A.biUnion (fun c => {c.map c.left, c.map c.right})
  let S : Set X := ↑vertices
  have hS : S.Finite := vertices.finite_toSet
  have hc (c : CompactIntervalArc X) (hc : c ∈ A) :
      c.map c.left ∈ S ∧ c.map c.right ∈ S := by
    constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨c, hc, ?_⟩ <;> simp
  have he (c : A) : ∃ E : Finset (Set X), (∀ e ∈ E, IsCutArc S e) ∧
      c.val.closedRange \ S = ⋃ e ∈ E, e :=
    c.val.exists_cut_edges hS (hc c.val c.property).1 (hc c.val c.property).2
  choose edges hedge hcov using he
  let E := Finset.univ.biUnion edges
  refine ⟨S, hS, hc, E, ?_, ?_⟩
  · intro e he
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
    exact hedge c e hec
  · ext x
    constructor
    · intro hx
      obtain ⟨c, hcA, hxc⟩ := hcover x
      have hx' : x ∈ ⋃ e ∈ edges ⟨c, hcA⟩, e := (hcov ⟨c, hcA⟩) ▸ ⟨hxc, hx⟩
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx'
      exact mem_iUnion₂.mpr ⟨e, Finset.mem_biUnion.mpr ⟨⟨c, hcA⟩, Finset.mem_univ _, he⟩, hxe⟩
    · intro hx
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
      exact (hedge c e hec).subset_compl hxe

end Shock.Fredholm.Continuation
