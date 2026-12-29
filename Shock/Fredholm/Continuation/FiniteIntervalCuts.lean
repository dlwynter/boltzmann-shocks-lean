-- Adapted from the supplied BGK/FiniteIntervalCuts.lean for Lean 4.34.1.
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen

/-! # Finite cuts and connected interval pieces for the parity argument -/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set

/-- Cutting a closed real interval at finitely many points leaves each
remaining point between two consecutive cuts. The endpoints are included
among the cuts. -/
theorem exists_consecutive_cuts {α : Type*} [LinearOrder α] (s : Finset α) {a b x : α}
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ Ioo a b) (hxs : x ∉ s) :
    ∃ u ∈ s, ∃ v ∈ s, a ≤ u ∧ v ≤ b ∧ u < x ∧ x < v ∧
      ∀ y ∈ s, y ∉ Ioo u v := by
  classical
  let l := s.filter (· < x)
  let r := s.filter (x < ·)
  have hl : l.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hx.1⟩⟩
  have hr : r.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hx.2⟩⟩
  let u := l.max' hl
  let v := r.min' hr
  have hu : u ∈ l := l.max'_mem hl
  have hv : v ∈ r := r.min'_mem hr
  obtain ⟨hus, hux⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvs, hxv⟩ := Finset.mem_filter.mp hv
  refine ⟨u, hus, v, hvs, l.le_max' a (Finset.mem_filter.mpr ⟨ha, hx.1⟩),
    r.min'_le b (Finset.mem_filter.mpr ⟨hb, hx.2⟩), hux, hxv, ?_⟩
  intro y hy hbetween
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hle : y ≤ u := l.le_max' y (Finset.mem_filter.mpr ⟨hy, hyx⟩)
    exact (not_lt_of_ge hle) hbetween.1
  · exact hxs hy
  · have hle : v ≤ y := r.min'_le y (Finset.mem_filter.mpr ⟨hy, hxy⟩)
    exact (not_lt_of_ge hle) hbetween.2

/-- A connected clopen interval piece is exactly one connected component.
This identifies the pieces obtained by cutting a compact interval atlas. -/
theorem connected_clopen_eq_component {X : Type*} [TopologicalSpace X]
    {S : Set X} (hconn : IsConnected S) (hclopen : IsClopen S) {x : X} (hx : x ∈ S) :
    S = connectedComponent x :=
  Subset.antisymm (hconn.subset_connectedComponent hx) (hclopen.connectedComponent_subset hx)

end Shock.Fredholm.Continuation
