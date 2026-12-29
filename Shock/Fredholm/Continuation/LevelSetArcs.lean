-- Adapted from the supplied BGK/LevelSetArcs.lean for Lean 4.34.1.
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Shock.Fredholm.Continuation.CompactIntervalParity
import Shock.Fredholm.Continuation.LevelSetHomeomorph

/-! # Embedded compact arcs in actual implicit-function level charts -/

noncomputable section
namespace Shock.Fredholm.Continuation
open Set Topology Filter Classical

variable {E F : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace F]

/-- Restrict a genuine ambient level chart to a closed coordinate interval.
The interval lies in the specified level subset `Z`, with its original
subspace topology. Its open interior is open in that entire subset. -/
theorem exists_compact_level_arc {Z : Set E} (p : Z) {f : E → F} {v : F}
    (hZ : ∀ x ∈ Z, f x = v) (e : OpenPartialHomeomorph E (F × ℝ))
    (he : ∀ x, (e x).1 = f x) {a b : ℝ} (hab : a < b)
    (hI : ∀ t ∈ Icc a b, (v, t) ∈ e.target ∧ e.symm (v, t) ∈ Z) :
    ∃ c : CompactIntervalArc Z, c.left = a ∧ c.right = b ∧
      ∀ t ∈ Icc a b, (c.map t : E) = e.symm (v, t) := by
  let g : ℝ → Z := fun t => if ht : t ∈ Icc a b then ⟨e.symm (v, t), (hI t ht).2⟩ else p
  have hg (t : ℝ) (ht : t ∈ Icc a b) : (g t : E) = e.symm (v, t) := by
    simp only [g, dite_eq_left ht]
  have hc : ContinuousOn g (Icc a b) := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (e.continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => (hI t ht).1)).congr hg
  have hi : InjOn g (Icc a b) := by
    intro s hs t ht hst
    have hval := congrArg (fun x : Z => (x : E)) hst
    rw [hg s hs, hg t ht] at hval
    exact congrArg Prod.snd (e.symm.injOn (hI s hs).1 (hI t ht).1 hval)
  have hcoord : g '' Ioo a b =
      {x : Z | (x : E) ∈ e.source ∧ (e x).2 ∈ Ioo a b} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (g t : E) ∈ e.source ∧ (e (g t)).2 ∈ Ioo a b
      rw [hg t (Ioo_subset_Icc_self ht)]
      exact ⟨e.map_target (hI t (Ioo_subset_Icc_self ht)).1,
        by rw [e.right_inv (hI t (Ioo_subset_Icc_self ht)).1]; exact ht⟩
    · rintro ⟨hx, htx⟩
      refine ⟨(e x).2, htx, ?_⟩
      apply Subtype.ext
      rw [hg _ (Ioo_subset_Icc_self htx)]
      have heq : (v, (e x).2) = e x := Prod.ext ((he x).trans (hZ x x.property)).symm rfl
      rw [heq, e.left_inv hx]
  have ho : IsOpen (g '' Ioo a b) := by
    rw [hcoord]
    exact (e.continuousOn.snd.isOpen_inter_preimage e.open_source isOpen_Ioo).preimage
      continuous_subtype_val
  exact ⟨⟨g, a, b, hab, hc, hi, ho⟩, rfl, rfl, hg⟩

/-- At an interior point, a neighborhood of the ambient level is enough to
produce a compact interval arc containing that point in its open interior. -/
theorem exists_interior_level_arc {Z : Set E} (p : Z) {f : E → F} {v : F}
    (hZ : ∀ x ∈ Z, f x = v) (e : OpenPartialHomeomorph E (F × ℝ))
    (he : ∀ x, (e x).1 = f x) (hp : (p : E) ∈ e.source)
    (hnear : ∀ᶠ t in 𝓝 (e p).2, (v, t) ∈ e.target ∧ e.symm (v, t) ∈ Z) :
    ∃ c : CompactIntervalArc Z, p ∈ c.openRange := by
  obtain ⟨a, b, _, hnhds, hI⟩ := exists_Icc_mem_subset_of_mem_nhds hnear
  have ht : (e p).2 ∈ Ioo a b := Icc_mem_nhds_iff.mp hnhds
  obtain ⟨c, hca, hcb, hmap⟩ := exists_compact_level_arc p hZ e he (ht.1.trans ht.2) hI
  refine ⟨c, (e p).2, ?_, ?_⟩
  · simpa only [hca, hcb] using ht
  · apply Subtype.ext
    rw [hmap _ (Ioo_subset_Icc_self ht)]
    have heq : (v, (e p).2) = e p := Prod.ext ((he p).trans (hZ p p.property)).symm rfl
    rw [heq, e.left_inv hp]

/-- At a slab endpoint, when the second chart coordinate is exactly the
parameter, the same construction gives a genuine half-interval neighborhood.
This proves the endpoint condition required by boundary parity. -/
theorem exists_initial_level_arc {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {Z : Set (ℝ × Y)} (p : Z) {f : (ℝ × Y) → F} {v : F}
    (hZ : ∀ x ∈ Z, f x = v) (e : OpenPartialHomeomorph (ℝ × Y) (F × ℝ))
    (he : ∀ x, e x = (f x, x.1)) (hp : (p : ℝ × Y) ∈ e.source)
    (hlower : ∀ x ∈ Z, (p : ℝ × Y).1 ≤ x.1)
    (hnear : ∀ᶠ t in 𝓝 (p : ℝ × Y).1,
      (v, t) ∈ e.target ∧ ((p : ℝ × Y).1 ≤ t → e.symm (v, t) ∈ Z)) :
    ∃ c : CompactIntervalArc Z, c.map c.left = p ∧ c.closedRange ∈ 𝓝 p := by
  let a := (p : ℝ × Y).1
  obtain ⟨u, b, _, hnhds, hI⟩ := exists_Icc_mem_subset_of_mem_nhds hnear
  have ht : a ∈ Ioo u b := Icc_mem_nhds_iff.mp hnhds
  have hI' (t : ℝ) (ht' : t ∈ Icc a b) : (v, t) ∈ e.target ∧ e.symm (v, t) ∈ Z := by
    have hh := hI ⟨ht.1.le.trans ht'.1, ht'.2⟩
    exact ⟨hh.1, hh.2 ht'.1⟩
  obtain ⟨c, hca, hcb, hmap⟩ := exists_compact_level_arc p hZ e
    (fun x => congrArg Prod.fst (he x)) ht.2 hI'
  have hcp : c.map c.left = p := by
    apply Subtype.ext
    rw [hca, hmap _ (left_mem_Icc.mpr ht.2.le)]
    have heq : (v, a) = e p := by rw [he, hZ p p.property]
    rw [heq, e.left_inv hp]
  refine ⟨c, hcp, ?_⟩
  let N : Set Z := {x | (x : ℝ × Y) ∈ e.source ∧ (e x).2 < b}
  have hN : IsOpen N :=
    (e.continuousOn.snd.isOpen_inter_preimage e.open_source isOpen_Iio).preimage
      continuous_subtype_val
  have hpN : p ∈ N := ⟨hp, by rw [he]; exact ht.2⟩
  apply mem_of_superset (hN.mem_nhds hpN)
  intro x hx
  have hxe : (e x).2 = (x : ℝ × Y).1 := congrArg Prod.snd (he x)
  have htx : (e x).2 ∈ Icc a b := ⟨hxe ▸ hlower x x.property, hx.2.le⟩
  refine ⟨(e x).2, by simpa only [hca, hcb] using htx, ?_⟩
  apply Subtype.ext
  rw [hmap _ htx]
  have heq : (v, (e x).2) = e x := by rw [he, hZ x x.property]
  rw [heq, e.left_inv hx.1]

end Shock.Fredholm.Continuation

namespace Shock.Fredholm.Continuation
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The genuine one-dimensional kernel of a surjective Fredholm derivative
gives a real coordinate on the level set. -/
theorem exists_real_fredholm_level_chart {f : E → F} {a : E} {T : E →L[ℝ] F}
    (hc : ContDiffAt ℝ 2 f a) (hd : HasFDerivAt f T a)
    (hF : T.IsFredholm) (hs : Function.Surjective T)
    (hdim : Module.finrank ℝ T.ker = 1) :
    ∃ e : OpenPartialHomeomorph E (F × ℝ),
      a ∈ e.source ∧ (∀ x, (e x).1 = f x) := by
  letI := hF.finite_ker
  obtain ⟨e, hea, _, hef, _, _⟩ := exists_smooth_fredholm_level_chart hc hd hF hs
  let k : T.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (E := T.ker) (F := ℝ) (by simpa only [Module.finrank_self] using hdim)
  let H : (F × T.ker) ≃ₜ (F × ℝ) := (Homeomorph.refl F).prodCongr k.toHomeomorph
  refine ⟨e.transHomeomorph H, hea, ?_⟩
  intro x
  exact hef x

end Shock.Fredholm.Continuation
