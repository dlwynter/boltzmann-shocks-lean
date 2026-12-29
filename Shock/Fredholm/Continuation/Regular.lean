import Shock.Fredholm.Continuation.Reduction

/-! Simultaneous regular values in the finite-dimensional quotient charts.
Adapted from the supplied BGKRegularValues argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Shock.Fredholm.Continuation
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem perturb_regular {f : E → F} (V : Submodule ℝ F) [FiniteDimensional ℝ V]
    {N C : Set E} (ho : IsOpen N) (hgood : ∀ x ∈ N, IndexOne f x)
    (hV : ∀ x ∈ N, (fderiv ℝ f x).range ⊔ V = ⊤)
    (hC : IsCompact C) (hCN : C ⊆ N ∩ Level V f) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : F, v ∈ V ∧ ‖v‖ < ε ∧ ∀ z ∈ C, f z = v → Function.Surjective (fderiv ℝ f z) := by
  classical
  have hlocal (z : C) := reduced_patch V ho hgood hV (hCN z.property).1 (hCN z.property).2
  choose g D U hD hU hzU hg hmap hcover using hlocal
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover U hU (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hzU ⟨z,hz⟩⟩)
  let P := (Submodule.ClosedComplemented.of_finiteDimensional V).choose
  have hP : ∀ v : V, P v = v := (Submodule.ClosedComplemented.of_finiteDimensional V).choose_spec
  let Meas : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let K := fun i : s => (levelDeriv V f i.val.val).ker
  have hh (i : s) := reduced_deriv V (hgood _ (hCN i.val.property).1)
    (hV _ (hCN i.val.property).1)
  let : ∀ i : s, FiniteDimensional ℝ (K i) := fun i => (hh i).1.finite_ker
  have hdiff : ContDiffOn ℝ 2 f N := fun x hx => (hgood _ hx).1.contDiffWithinAt
  have hparam (i : s) : ContDiffOn ℝ 2 (fun k => P (f (g i.val k))) (D i.val) :=
    P.contDiff.comp_contDiffOn (hdiff.comp (hg _) (fun k hk => (hmap _ k hk).1))
  obtain ⟨v,hv,hreg⟩ := exists_small_common_regular_value (F := V) (fun i : s => ↥(K i))
    (fun i k => P (f (g i.val k))) (fun i => D i.val)
    (fun i => hD i.val) hparam (fun i => (hh i).2.2.le) Measure.addHaar hε
  refine ⟨v,v.property,hv,fun z hz he => ?_⟩
  obtain ⟨i,his,hzi⟩ := mem_iUnion₂.mp (hs hz)
  obtain ⟨k,hk,hkz⟩ := hcover i ⟨hzi,(hCN hz).2⟩
  have hrv : P (f (g i k)) = v := by rw [hkz,he]; exact hP v
  have hred := hreg ⟨i,his⟩ k hk hrv
  have hdg := ((hg i).contDiffAt ((hD i).mem_nhds hk)).differentiableAt (by norm_num)
  have hlev : (fun u => V.mkQL (f (g i u))) =ᶠ[𝓝 k] 0 := by
    filter_upwards [(hD i).mem_nhds hk] with u hu
    exact (hmap i _ hu).2
  have hu := (hmap i k hk).1
  have hd := ((hgood _ hu).1.differentiableAt (by norm_num)).hasFDerivAt
  have hsurj := full_surjective_of_regular_level_chart hd hdg.hasFDerivAt V P hP
    (reduced_deriv V (hgood _ hu) (hV _ hu)).2.1 hlev hred
  rwa [hkz] at hsurj

end Shock.Fredholm.Continuation
