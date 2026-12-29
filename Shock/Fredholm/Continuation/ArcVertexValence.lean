-- Adapted from the supplied BGK/ArcVertexValence.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.FiniteArcDecomposition
import Mathlib.Topology.ClusterPt

/-! # Valence of cut vertices in interval and half-interval charts -/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set Topology Filter Classical

variable {X : Type*} [TopologicalSpace X] [T2Space X]

namespace CompactIntervalArc

theorem exists_next_vertex (c : CompactIntervalArc X) {S : Set X} (hS : S.Finite)
    (hb : c.map c.right ∈ S) {t : ℝ} (ht : c.left ≤ t) (htr : t < c.right) :
    ∃ v, t < v ∧ v ≤ c.right ∧ c.map v ∈ S ∧ c.map '' Ioo t v ⊆ Sᶜ := by
  classical
  have hm : MapsTo c.map (Icc c.left c.right ∩ c.map ⁻¹' S) S := fun _ hx => hx.2
  have hT := Set.Finite.of_injOn hm (c.injective.mono inter_subset_left) hS
  let T := hT.toFinset.filter (t < ·)
  have hTr : c.right ∈ T := Finset.mem_filter.mpr
    ⟨hT.mem_toFinset.mpr ⟨right_mem_Icc.mpr c.lt.le, hb⟩, htr⟩
  let v := T.min' ⟨c.right, hTr⟩
  have hv := Finset.mem_filter.mp (T.min'_mem ⟨c.right, hTr⟩)
  have hv' := hT.mem_toFinset.mp hv.1
  refine ⟨v, hv.2, hv'.1.2, hv'.2, ?_⟩
  rintro x ⟨q, hq, rfl⟩ hqS
  have hqT : q ∈ T := Finset.mem_filter.mpr
    ⟨hT.mem_toFinset.mpr ⟨⟨ht.trans hq.1.le, hq.2.le.trans hv'.1.2⟩, hqS⟩, hq.1⟩
  exact (not_lt_of_ge (T.min'_le q hqT)) hq.2

theorem exists_previous_vertex (c : CompactIntervalArc X) {S : Set X} (hS : S.Finite)
    (ha : c.map c.left ∈ S) {t : ℝ} (hlt : c.left < t) (ht : t ≤ c.right) :
    ∃ u, c.left ≤ u ∧ u < t ∧ c.map u ∈ S ∧ c.map '' Ioo u t ⊆ Sᶜ := by
  classical
  have hm : MapsTo c.map (Icc c.left c.right ∩ c.map ⁻¹' S) S := fun _ hx => hx.2
  have hT := Set.Finite.of_injOn hm (c.injective.mono inter_subset_left) hS
  let T := hT.toFinset.filter (· < t)
  have hTl : c.left ∈ T := Finset.mem_filter.mpr
    ⟨hT.mem_toFinset.mpr ⟨left_mem_Icc.mpr c.lt.le, ha⟩, hlt⟩
  let u := T.max' ⟨c.left, hTl⟩
  have hu := Finset.mem_filter.mp (T.max'_mem ⟨c.left, hTl⟩)
  have hu' := hT.mem_toFinset.mp hu.1
  refine ⟨u, hu'.1.1, hu.2, hu'.2, ?_⟩
  rintro x ⟨q, hq, rfl⟩ hqS
  have hqT : q ∈ T := Finset.mem_filter.mpr
    ⟨hT.mem_toFinset.mpr ⟨⟨hu'.1.1.trans hq.1.le, hq.2.le.trans ht⟩, hqS⟩, hq.2⟩
  exact (not_lt_of_ge (T.le_max' q hqT)) hq.1

/-- A shorter initial closed subarc is still a neighborhood of a genuine
half-interval endpoint. This uses compactness and injectivity of the chart. -/
theorem initial_subarc_mem_nhds (c : CompactIntervalArc X)
    (hc : c.closedRange ∈ 𝓝 (c.map c.left)) {v : ℝ}
    (hv : c.left < v) (hvr : v ≤ c.right) :
    c.map '' Icc c.left v ∈ 𝓝 (c.map c.left) := by
  have hclosed : IsClosed (c.map '' Icc v c.right) :=
    (isCompact_Icc.image_of_continuousOn
      (c.continuous.mono (Icc_subset_Icc hv.le le_rfl))).isClosed
  have hn : c.map c.left ∉ c.map '' Icc v c.right := by
    rintro ⟨q, hq, he⟩
    have hqa : q = c.left := c.injective ⟨hv.le.trans hq.1, hq.2⟩
      (left_mem_Icc.mpr c.lt.le) he
    exact (not_le_of_gt hv) (hqa ▸ hq.1)
  filter_upwards [hc, hclosed.isOpen_compl.mem_nhds hn] with x hx hnx
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨q, ⟨hq.1, ?_⟩, rfl⟩
  by_contra hqv
  exact hnx ⟨q, ⟨(lt_of_not_ge hqv).le, hq.2⟩, rfl⟩

end CompactIntervalArc

theorem cut_arc_mem_edge_cover {S : Set X} {E : Finset (Set X)}
    (hE : ∀ e ∈ E, IsCutArc S e) (hcover : Sᶜ = ⋃ e ∈ E, e)
    {d : Set X} (hd : IsCutArc S d) : d ∈ E := by
  obtain ⟨x, hx⟩ := hd.nonempty
  have hx' : x ∈ ⋃ e ∈ E, e := hcover ▸ hd.subset_compl hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx'
  have heq := hd.eq_of_inter (hE e he) ⟨x, hx, hxe⟩
  exact heq.symm ▸ he

/-- An interior chart point has exactly two incident global edges. -/
theorem incident_edges_card_two {S : Set X} (hS : S.Finite) {E : Finset (Set X)}
    (hE : ∀ e ∈ E, IsCutArc S e) (hcover : Sᶜ = ⋃ e ∈ E, e)
    (c : CompactIntervalArc X) (ha : c.map c.left ∈ S) (hb : c.map c.right ∈ S)
    {t : ℝ} (ht : t ∈ Ioo c.left c.right) (hx : c.map t ∈ S) :
    (E.filter (fun e => c.map t ∈ closure e)).card = 2 := by
  classical
  obtain ⟨u, hau, hut, huS, hu⟩ := c.exists_previous_vertex hS ha ht.1 ht.2.le
  obtain ⟨v, htv, hvb, hvS, hv⟩ := c.exists_next_vertex hS hb ht.1.le ht.2
  let L := c.map '' Ioo u t
  let R := c.map '' Ioo t v
  have hL : IsCutArc S L := ⟨c.restrict u t hau hut ht.2.le, rfl, huS, hx, hu⟩
  have hR : IsCutArc S R := ⟨c.restrict t v ht.1.le htv hvb, rfl, hx, hvS, hv⟩
  have hLE := cut_arc_mem_edge_cover hE hcover hL
  have hRE := cut_arc_mem_edge_cover hE hcover hR
  have hxL : c.map t ∈ closure L := by
    rw [closure_arc_interior hut (c.continuous.mono (Icc_subset_Icc hau ht.2.le))]
    exact ⟨t, right_mem_Icc.mpr hut.le, rfl⟩
  have hxR : c.map t ∈ closure R := by
    rw [closure_arc_interior htv (c.continuous.mono (Icc_subset_Icc ht.1.le hvb))]
    exact ⟨t, left_mem_Icc.mpr htv.le, rfl⟩
  have hLR : L ≠ R := by
    intro he
    obtain ⟨x, q, hq, rfl⟩ := hL.nonempty
    obtain ⟨r, hr, heq⟩ := he ▸ (show c.map q ∈ L from ⟨q, hq, rfl⟩)
    have hrq : r = q := c.injective ⟨ht.1.le.trans hr.1.le, hr.2.le.trans hvb⟩
      ⟨hau.trans hq.1.le, hq.2.le.trans ht.2.le⟩ heq
    exact (not_lt_of_ge (hrq ▸ hr.1.le)) hq.2
  have hN : c.map '' Ioo u v ∈ 𝓝 (c.map t) :=
    (isOpen_arc_subinterval c.continuous c.injective c.open_interior hau hvb).mem_nhds
      ⟨t, ⟨hut, htv⟩, rfl⟩
  have heq : E.filter (fun e => c.map t ∈ closure e) = {L, R} := by
    ext e
    constructor
    · intro he
      obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he
      obtain ⟨y, hyN, hye⟩ := mem_closure_iff_nhds.mp hxe _ hN
      obtain ⟨q, hq, rfl⟩ := hyN
      have hqt : q ≠ t := by
        intro h
        exact (hE e heE).subset_compl hye (h.symm ▸ hx)
      rcases lt_or_gt_of_ne hqt with hqt | htq
      · have heL := (hE e heE).eq_of_inter hL ⟨c.map q, hye, q, ⟨hq.1, hqt⟩, rfl⟩
        simp [heL]
      · have heR := (hE e heE).eq_of_inter hR ⟨c.map q, hye, q, ⟨htq, hq.2⟩, rfl⟩
        simp [heR]
    · intro he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Finset.mem_filter.mpr ⟨hLE, hxL⟩
      · have heR : e = R := Finset.mem_singleton.mp he
        subst e
        exact Finset.mem_filter.mpr ⟨hRE, hxR⟩
  rw [heq]
  simp [hLR]

/-- A half-interval endpoint has exactly one incident global edge. -/
theorem incident_edges_card_one {S : Set X} (hS : S.Finite) {E : Finset (Set X)}
    (hE : ∀ e ∈ E, IsCutArc S e) (hcover : Sᶜ = ⋃ e ∈ E, e)
    (c : CompactIntervalArc X) (ha : c.map c.left ∈ S) (hb : c.map c.right ∈ S)
    (hc : c.closedRange ∈ 𝓝 (c.map c.left)) :
    (E.filter (fun e => c.map c.left ∈ closure e)).card = 1 := by
  classical
  obtain ⟨v, hav, hvb, hvS, hv⟩ := c.exists_next_vertex hS hb le_rfl c.lt
  let R := c.map '' Ioo c.left v
  have hR : IsCutArc S R := ⟨c.restrict c.left v le_rfl hav hvb, rfl, ha, hvS, hv⟩
  have hRE := cut_arc_mem_edge_cover hE hcover hR
  have hxR : c.map c.left ∈ closure R := by
    rw [closure_arc_interior hav (c.continuous.mono (Icc_subset_Icc le_rfl hvb))]
    exact ⟨c.left, left_mem_Icc.mpr hav.le, rfl⟩
  have hN := c.initial_subarc_mem_nhds hc hav hvb
  have heq : E.filter (fun e => c.map c.left ∈ closure e) = {R} := by
    ext e
    constructor
    · intro he
      obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he
      obtain ⟨y, hyN, hye⟩ := mem_closure_iff_nhds.mp hxe _ hN
      obtain ⟨q, hq, rfl⟩ := hyN
      have hqa : c.left ≠ q := by
        intro h
        exact (hE e heE).subset_compl hye (h ▸ ha)
      have hqv : q ≠ v := by
        intro h
        exact (hE e heE).subset_compl hye (h.symm ▸ hvS)
      have heR := (hE e heE).eq_of_inter hR
        ⟨c.map q, hye, q, ⟨lt_of_le_of_ne hq.1 hqa, lt_of_le_of_ne hq.2 hqv⟩, rfl⟩
      exact Finset.mem_singleton.mpr heR
    · intro he
      have heR := Finset.mem_singleton.mp he
      subst e
      exact Finset.mem_filter.mpr ⟨hRE, hxR⟩
  rw [heq, Finset.card_singleton]

end Shock.Fredholm.Continuation
