-- Adapted from the supplied BGK/CompactIntervalParity.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.ArcVertexValence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Compact one-dimensional boundary parity

A compact Hausdorff space with interval charts everywhere except one
half-interval endpoint cannot exist. The proof constructs a finite arc
decomposition and counts its actual incidences, twice for each edge.
-/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set Topology Filter Classical
open scoped BigOperators

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem arc_incidence_count {S : Set X} (hS : S.Finite) (E : Finset (Set X))
    (hE : ∀ e ∈ E, IsCutArc S e) :
    ∑ x ∈ hS.toFinset, (E.filter (fun e => x ∈ closure e)).card = E.card * 2 := by
  have hb (e : Set X) (he : e ∈ E) :
      (hS.toFinset.filter (fun x => x ∈ closure e)).card = 2 := by
    obtain ⟨u, hu, v, hv, huv, hpair⟩ := (hE e he).boundary_pair
    have heq : hS.toFinset.filter (fun x => x ∈ closure e) = {u, v} := by
      ext x
      simp only [Finset.mem_filter, hS.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      rw [and_comm, ← mem_inter_iff, hpair]
      rfl
    rw [heq]
    simp [huv]
  calc
    _ = ∑ e ∈ E, (hS.toFinset.filter (fun x => x ∈ closure e)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = E.card * 2 := Finset.sum_const_nat hb

/-- A compact interval atlas has no singleton boundary. Neither a finite
edge decomposition nor the valence of its vertices is assumed: both are
constructed from the actual charts in the proof. -/
theorem no_single_boundary_compact_interval_atlas [CompactSpace X] (p : X)
    (cp : CompactIntervalArc X) (hp : cp.map cp.left = p)
    (hcp : cp.closedRange ∈ 𝓝 p)
    (hint : ∀ x : X, x ≠ p → ∃ c : CompactIntervalArc X, x ∈ c.openRange) : False := by
  have hcharts : ∀ x : X, ∃ c : CompactIntervalArc X, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ W ⊆ c.closedRange ∧
        ∀ y ∈ W, y ≠ p → y ∈ c.openRange := by
    intro x
    by_cases hxp : x = p
    · subst x
      refine ⟨cp, interior cp.closedRange \ {cp.map cp.right},
        isOpen_interior.sdiff isClosed_singleton, ?_, ?_, ?_⟩
      · exact ⟨mem_interior_iff_mem_nhds.mpr hcp, by
          simpa only [mem_singleton_iff, ← hp] using cp.endpoints_ne⟩
      · exact fun _ hy => interior_subset hy.1
      · intro y hy hne
        obtain ⟨t, ht, rfl⟩ := interior_subset hy.1
        have hlt : cp.left ≠ t := by
          intro h
          exact hne (by rw [← h, hp])
        have htr : t ≠ cp.right := by
          intro h
          exact hy.2 (by simp [h])
        exact ⟨t, ⟨lt_of_le_of_ne ht.1 hlt, lt_of_le_of_ne ht.2 htr⟩, rfl⟩
    · obtain ⟨c, hcx⟩ := hint x hxp
      refine ⟨c, c.openRange, c.open_interior, hcx, ?_, fun _ hy _ => hy⟩
      exact image_mono Ioo_subset_Icc_self
  choose c W hW hxW hWc hWi using hcharts
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  let A := insert cp (T.image c)
  have hA (x : X) : ∃ a ∈ A, x ∈ a.closedRange := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    exact ⟨c i, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩), hWc i hxi⟩
  obtain ⟨S, hS, hends, E, hE, hcover⟩ := exists_finite_arc_decomposition A hA
  have hcpA : cp ∈ A := Finset.mem_insert_self _ _
  have hpS : p ∈ S := hp ▸ (hends cp hcpA).1
  have hdegp : (E.filter (fun e => p ∈ closure e)).card = 1 := by
    rw [← hp]
    exact incident_edges_card_one hS hE hcover cp (hends cp hcpA).1
      (hends cp hcpA).2 (hp.symm ▸ hcp)
  have hdeg (x : X) (hx : x ∈ S) (hne : x ≠ p) :
      (E.filter (fun e => x ∈ closure e)).card = 2 := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    obtain ⟨t, ht, htx⟩ := hWi i x hxi hne
    have hcA : c i ∈ A := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    rw [← htx] at hx ⊢
    exact incident_edges_card_two hS hE hcover (c i) (hends _ hcA).1 (hends _ hcA).2 ht hx
  have hcount := arc_incidence_count hS E hE
  have hsum := Finset.sum_erase_add hS.toFinset
    (fun x => (E.filter (fun e => x ∈ closure e)).card) (hS.mem_toFinset.mpr hpS)
  have herase : ∑ x ∈ hS.toFinset.erase p, (E.filter (fun e => x ∈ closure e)).card =
      (hS.toFinset.erase p).card * 2 := by
    apply Finset.sum_const_nat
    intro x hx
    exact hdeg x (hS.mem_toFinset.mp (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
  rw [herase, hdegp, hcount] at hsum
  omega

end Shock.Fredholm.Continuation
