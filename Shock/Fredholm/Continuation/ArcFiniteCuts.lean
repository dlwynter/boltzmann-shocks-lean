-- Adapted from the supplied BGK/ArcFiniteCuts.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.ArcCutComponents

/-! # Finite decomposition of an embedded interval at finitely many vertices -/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem isOpen_arc_subinterval {f : ℝ → X} {a b u v : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (ho : IsOpen (f '' Ioo a b)) (hu : a ≤ u) (hv : v ≤ b) :
    IsOpen (f '' Ioo u v) := by
  have he : IsEmbedding (fun t : Icc a b => f t) :=
    (hf.domRestrict.isClosedEmbedding hi.injective).isEmbedding
  have he' : IsEmbedding (fun t : Ioo a b => f t) :=
    he.comp (IsEmbedding.inclusion Ioo_subset_Icc_self)
  have hr : range (fun t : Ioo a b => f t) = f '' Ioo a b := by
    ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.property, ht⟩,
      fun ⟨t, ht, heq⟩ => ⟨⟨t, ht⟩, heq⟩⟩
  have hmap : IsOpenMap (fun t : Ioo a b => f t) :=
    he'.isInducing.isOpenMap (hr.symm ▸ ho)
  have hsub : IsOpen (Subtype.val ⁻¹' Ioo u v : Set (Ioo a b)) :=
    isOpen_Ioo.preimage continuous_subtype_val
  convert hmap _ hsub using 1
  ext x
  constructor
  · rintro ⟨t, ht, htx⟩
    exact ⟨⟨t, ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩⟩, ht, htx⟩
  · rintro ⟨t, ht, htx⟩
    exact ⟨t, ht, htx⟩

/-- The finite gap collection is constructed from all consecutive preimages
of vertices. Every remaining point of the arc belongs to one of these gaps. -/
theorem exists_finite_arc_cut_gaps {f : ℝ → X} {a b : ℝ}
    (hi : InjOn f (Icc a b)) {S : Set X} (hS : S.Finite)
    (ha : f a ∈ S) (hb : f b ∈ S) (hab : a < b) :
    ∃ gaps : Finset (ℝ × ℝ),
      (∀ p ∈ gaps, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
        f p.1 ∈ S ∧ f p.2 ∈ S ∧ f '' Ioo p.1 p.2 ⊆ Sᶜ) ∧
      (f '' Icc a b) \ S = ⋃ p ∈ gaps, f '' Ioo p.1 p.2 := by
  classical
  have hm : MapsTo f (Icc a b ∩ f ⁻¹' S) S := fun _ hx => hx.2
  have hT : (Icc a b ∩ f ⁻¹' S).Finite :=
    Set.Finite.of_injOn hm (hi.mono inter_subset_left) hS
  let T := hT.toFinset
  have hTm (t : ℝ) : t ∈ T ↔ t ∈ Icc a b ∧ f t ∈ S := hT.mem_toFinset
  have haT : a ∈ T := (hTm a).mpr ⟨left_mem_Icc.mpr hab.le, ha⟩
  have hbT : b ∈ T := (hTm b).mpr ⟨right_mem_Icc.mpr hab.le, hb⟩
  let gaps := (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ ∀ t ∈ T, t ∉ Ioo p.1 p.2)
  have hgaps (p : ℝ × ℝ) : p ∈ gaps ↔
      p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ ∀ t ∈ T, t ∉ Ioo p.1 p.2 := by
    simp only [gaps, Finset.mem_filter, Finset.mem_product, and_assoc]
  have hprops (p : ℝ × ℝ) (hp : p ∈ gaps) :
      a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ f p.1 ∈ S ∧ f p.2 ∈ S ∧
        f '' Ioo p.1 p.2 ⊆ Sᶜ := by
    obtain ⟨hpl, hpr, hlt, hn⟩ := (hgaps p).mp hp
    obtain ⟨hplab, hfl⟩ := (hTm p.1).mp hpl
    obtain ⟨hprab, hfr⟩ := (hTm p.2).mp hpr
    refine ⟨hplab.1, hlt, hprab.2, hfl, hfr, ?_⟩
    rintro x ⟨t, ht, rfl⟩ hft
    exact hn t ((hTm t).mpr
      ⟨⟨hplab.1.trans ht.1.le, ht.2.le.trans hprab.2⟩, hft⟩) ht
  refine ⟨gaps, hprops, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hft⟩
    have htn : t ∉ T := fun h => hft ((hTm t).mp h).2
    have hat : a < t := lt_of_le_of_ne ht.1 (by intro h; exact htn (h ▸ haT))
    have htb : t < b := lt_of_le_of_ne ht.2 (by intro h; exact htn (h.symm ▸ hbT))
    obtain ⟨u, hu, v, hv, _, _, hut, htv, hn⟩ :=
      exists_consecutive_cuts T haT hbT ⟨hat, htb⟩ htn
    exact mem_iUnion₂.mpr ⟨(u, v), (hgaps _).mpr ⟨hu, hv, hut.trans htv, hn⟩,
      ⟨t, ⟨hut, htv⟩, rfl⟩⟩
  · intro hx
    obtain ⟨p, hp, t, ht, rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨hpa, _, hpb, _, _, hfree⟩ := hprops p hp
    exact ⟨⟨t, ⟨hpa.trans ht.1.le, ht.2.le.trans hpb⟩, rfl⟩,
      hfree ⟨t, ht, rfl⟩⟩

end Shock.Fredholm.Continuation
