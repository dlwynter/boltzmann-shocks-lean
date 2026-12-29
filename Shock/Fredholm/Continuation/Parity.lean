import Shock.Fredholm.Continuation.LevelSetArcs
import Shock.Fredholm.Continuation.Reduction

/-! Parity for the regular half-space level. The construction of the arcs
uses the method of the supplied BGKStrongCrossing proof. -/
noncomputable section
open Set Topology Filter
namespace Shock.Fredholm.Continuation
set_option backward.isDefEq.respectTransparency false

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def halfLevel (f : ℝ × X → F) (U : Set (ℝ × X)) (a : ℝ) (v : F) :=
  {z | z ∈ U ∧ a ≤ z.1 ∧ f z = v}

lemma right_chart {f : ℝ × X → F} {z : ℝ × X} (hc : ContDiffAt ℝ 2 f z)
    (hi : ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℝ × X) (F × ℝ), z ∈ e.source ∧
      ∀ y, e y = (f y, y.1) := by
  have hs := hc.hasStrictFDerivAt' (hc.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  let φ := hs.implicitFunctionDataOfProdDomain hi
  have hpt : φ.pt = z := HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain _ _
  have hh := φ.pt_mem_toOpenPartialHomeomorph_source
  rw [hpt] at hh
  refine ⟨φ.toOpenPartialHomeomorph,hh,fun y => ?_⟩
  rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply]
  simp only [φ,HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
    HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain]

theorem parity_contradiction {f : ℝ × X → F} {U : Set (ℝ × X)} {a : ℝ} {v : F}
    (hu : IsOpen U) (hcompact : IsCompact (halfLevel f U a v))
    (hreg : ∀ z ∈ halfLevel f U a v, IndexOne f z ∧ Function.Surjective (fderiv ℝ f z))
    (e : OpenPartialHomeomorph (ℝ × X) (F × ℝ)) (he : ∀ z, e z = (f z,z.1))
    (hface : ∀ z ∈ U, z.1 = a → z ∈ e.source)
    (ht : (v,a) ∈ e.target) (hi : e.symm (v,a) ∈ U) : False := by
  let Z := halfLevel f U a v
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hcompact
  have hh := e.right_inv ht
  rw [he] at hh
  have h₁ : f (e.symm (v,a)) = v := congrArg Prod.fst hh
  have h₂ : (e.symm (v,a)).1 = a := congrArg Prod.snd hh
  let p : Z := ⟨e.symm (v,a),hi,h₂.ge,h₁⟩
  have hp : (p : ℝ × X).1 = a := h₂
  have hZ (z : ℝ × X) (hz : z ∈ Z) : f z = v := hz.2.2
  have hcp : ∃ c : CompactIntervalArc Z, c.map c.left = p ∧ c.closedRange ∈ 𝓝 p := by
    refine exists_initial_level_arc p hZ e he (e.map_target ht) (fun z hz => hp.le.trans hz.2.1) ?_
    rw [hp]
    have hcont : ContinuousAt (fun t => e.symm (v,t)) a :=
      (e.continuousAt_symm ht).comp (continuousAt_const.prodMk continuousAt_id)
    have htarget : ∀ᶠ t in 𝓝 a, (v,t) ∈ e.target :=
      (e.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht
    filter_upwards [htarget,hcont.eventually (hu.mem_nhds hi)] with t htt htu
    refine ⟨htt,fun hat => ⟨htu,?_,?_⟩⟩
    · have h := e.right_inv htt
      rw [he] at h
      exact hat.trans_eq (congrArg Prod.snd h).symm
    · have h := e.right_inv htt
      rw [he] at h
      exact congrArg Prod.fst h
  obtain ⟨cp,hcp₀,hcpN⟩ := hcp
  apply no_single_boundary_compact_interval_atlas p cp hcp₀ hcpN
  intro z hzp
  have hzU : (z : ℝ × X) ∈ U := z.property.1
  have hzv : f z = v := z.property.2.2
  have hza : a < (z : ℝ × X).1 := by
    apply lt_of_le_of_ne z.property.2.1
    intro ha
    apply hzp
    apply Subtype.ext
    have hz : e z = (v,a) := by rw [he,hzv,← ha]
    exact (e.left_inv (hface _ hzU ha.symm)).symm.trans (congrArg e.symm hz)
  obtain ⟨⟨hc,hf,hidx⟩,hs⟩ := hreg _ z.property
  have hdim : Module.finrank ℝ (fderiv ℝ f z).ker = 1 := by
    rw [LinearMap.index_of_surjective hs] at hidx
    exact_mod_cast hidx
  obtain ⟨d,hzd,hdf⟩ := exists_real_fredholm_level_chart hc
    (hc.differentiableAt (by norm_num)).hasFDerivAt hf hs hdim
  have hdz : d z = (v,(d z).2) := Prod.ext ((hdf z).trans hzv) rfl
  have ht' : (v,(d z).2) ∈ d.target := hdz ▸ d.map_source hzd
  have hinv : d.symm (v,(d z).2) = (z : ℝ × X) := hdz ▸ d.left_inv hzd
  have hg : Tendsto (fun t : ℝ => d.symm (v,t)) (𝓝 (d z).2) (𝓝 (z : ℝ × X)) := by
    have hcomp : ContinuousAt (fun t => d.symm (v,t)) (d z).2 :=
      (d.continuousAt_symm ht').comp (continuousAt_const.prodMk continuousAt_id)
    simpa only [hinv] using hcomp.tendsto
  have ht'' : ∀ᶠ t in 𝓝 (d z).2, (v,t) ∈ d.target :=
    (d.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht'
  have hslab : {q : ℝ × X | a < q.1} ∈ 𝓝 (z : ℝ × X) :=
    (isOpen_Ioi.preimage continuous_fst).mem_nhds hza
  apply exists_interior_level_arc z hZ d hdf hzd
  filter_upwards [ht'',hg.eventually (hu.mem_nhds hzU),hg.eventually hslab] with t htt htU htM
  exact ⟨htt,htU,htM.le,(hdf _).symm.trans (congrArg Prod.fst (d.right_inv htt))⟩

end Shock.Fredholm.Continuation
