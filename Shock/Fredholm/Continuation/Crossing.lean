import Shock.Fredholm.Continuation.Parity
import Shock.Fredholm.Continuation.Regular

/-! Continuation for an isolated compact family of zeros with a single
regular starting point. All finiteness and transversality properties of
the perturbed level are consequences of the hypotheses here. -/
noncomputable section
open Set Filter Topology Metric
namespace Shock.Fredholm.Continuation
set_option backward.isDefEq.respectTransparency false

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × X → F} {a b : ℝ}

lemma trap_half_level {K N : Set (ℝ × X)} (hK : IsCompact K) (hKN : K ⊆ N)
    (hzero : ∀ z ∈ K, f z = 0) (htrap : ∀ z ∈ N, a ≤ z.1 → f z = 0 → z ∈ K)
    (V : Submodule ℝ F) [FiniteDimensional ℝ V] (ho : IsOpen N)
    (hgood : ∀ x ∈ N, IndexOne f x) (hV : ∀ x ∈ N, (fderiv ℝ f x).range ⊔ V = ⊤)
    (e : OpenPartialHomeomorph (ℝ × X) (F × ℝ)) (he : ∀ z, e z = (f z,z.1))
    (hface : ∀ z ∈ N, z.1 = a → z ∈ e.source)
    (ht : (0,a) ∈ e.target) (hi : e.symm (0,a) ∈ K) : False := by
  obtain ⟨U,C,hu,hku,hun,hc,hcn,huc⟩ := compact_container V ho hgood hV hK hKN hzero
  let S := C ∩ {z | a ≤ z.1}
  have hs : IsCompact S := hc.inter_right (isClosed_Ici.preimage continuous_fst)
  have hsc : S ⊆ C := inter_subset_left
  have hfs : ContinuousOn f S :=
    fun x hx => (hgood x (hcn (hsc hx)).1).1.continuousAt.continuousWithinAt
  obtain ⟨ε,hε,hsmall⟩ := exists_small_perturbations_trapped hs hfs hu
    (fun x hx hz => hku (htrap x (hcn hx.1).1 hx.2 hz))
  have hn : ∀ᶠ v : F in 𝓝 0, (v,a) ∈ e.target ∧ e.symm (v,a) ∈ U := by
    have hcont : ContinuousAt (fun v => e.symm (v,a)) 0 :=
      (e.continuousAt_symm ht).comp (f := fun v : F => (v,a)) (continuousAt_id.prodMk continuousAt_const)
    exact inter_mem ((e.open_target.preimage (continuous_id.prodMk continuous_const)).mem_nhds ht)
      (hcont.eventually (hu.mem_nhds (hku hi)))
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨v,hv,hvsmall,hreg⟩ := perturb_regular V ho hgood hV hc hcn (lt_min hε hd)
  obtain ⟨hvt,hvu⟩ := hδ (mem_ball_zero_iff.mpr (lt_min_iff.mp hvsmall).2)
  have hm : V.mkQL v = 0 := by
    change v ∈ V.mkQ.ker
    rwa [V.ker_mkQ]
  have hh (z : ℝ × X) (hz : z ∈ halfLevel f U a v) : z ∈ S :=
    ⟨huc ⟨hz.1,show V.mkQL (f z) = 0 by rw [hz.2.2,hm]⟩,hz.2.1⟩
  have hcompact : IsCompact (halfLevel f U a v) := by
    have hz : halfLevel f U a v = S ∩ f ⁻¹' {v} := by
      ext z
      exact ⟨fun h => ⟨hh z h,h.2.2⟩,fun h =>
        ⟨hsmall z h.1 (by rw [show f z = v from h.2]; exact (lt_min_iff.mp hvsmall).1),
        h.1.2,h.2⟩⟩
    rw [hz]
    exact hs.of_isClosed_subset
      (hfs.preimage_isClosed_of_isClosed hs.isClosed isClosed_singleton) inter_subset_left
  exact parity_contradiction hu hcompact
    (fun z hz => ⟨hgood z (hun hz.1),hreg z (hsc (hh z hz)) hz.2.2⟩)
    e he (fun z hz => hface z (hun hz)) hvt hvu

def slab (P : ℝ × X → Prop) (a b : ℝ) := {z : ℝ × X | z.1 ∈ Icc a b ∧ P z}

theorem crossing {P : ℝ × X → Prop} (hab : a < b)
    (hK : IsCompact (slab P a b))
    (hzero : ∀ z ∈ slab P a b, f z = 0)
    (hgood : ∀ z ∈ slab P a b, IndexOne f z)
    (hisolate : ∀ z ∈ slab P a b, ∀ᶠ y in 𝓝 z, f y = 0 → P y)
    {w : X} (hw : P (a,w)) (huniq : ∀ u, P (a,u) → u = w)
    (hi : ((fderiv ℝ f (a,w)).comp (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible) :
    ∃ u, P (b,u) := by
  by_contra hn
  let K := slab P a b
  have h₀ : (a,w) ∈ K := ⟨⟨le_rfl,hab.le⟩,hw⟩
  obtain ⟨e,hee,he⟩ := right_chart (hgood _ h₀).1 hi
  have he₀ : e (a,w) = (0,a) := by rw [he,hzero _ h₀]
  have ht : (0,a) ∈ e.target := he₀ ▸ e.map_source hee
  have he' : e.symm (0,a) = (a,w) := he₀ ▸ e.left_inv hee
  obtain ⟨V,hV,L,hL,hKL,hVL⟩ := exists_common_finite_cokernel (fderiv ℝ f) hK
    (fun z hz => (hgood z hz).1.continuousAt_fderiv (by simp)) (fun z hz => (hgood z hz).2.1)
  let N := L ∩ {z | IndexOne f z} ∩ interior {z | f z = 0 → P z} ∩
    {z : ℝ × X | z.1 < b} ∩ ({z : ℝ × X | z.1 ≠ a} ∪ e.source)
  have ho : IsOpen N := (((hL.inter (indexOne_open f)).inter isOpen_interior).inter
    (isOpen_Iio.preimage continuous_fst)).inter
      ((isOpen_ne_fun continuous_fst continuous_const).union e.open_source)
  have hKN : K ⊆ N := by
    rintro ⟨t,u⟩ h
    refine ⟨⟨⟨⟨hKL h,hgood _ h⟩,mem_interior_iff_mem_nhds.mpr (hisolate _ h)⟩,?_⟩,?_⟩
    · exact lt_of_le_of_ne h.1.2 (fun htb => hn ⟨u,show P (b,u) by
        rw [← show t = b from htb]; exact h.2⟩)
    by_cases ha : t = a
    · subst t
      exact Or.inr (by rw [huniq u h.2]; exact hee)
    exact Or.inl ha
  refine trap_half_level hK hKN hzero ?_ V ho (fun _ hz => hz.1.1.1.2)
    (fun z hz => hVL z hz.1.1.1.1) e he ?_ ht (he'.symm ▸ h₀)
  · intro z hz ha hf
    exact ⟨⟨ha,le_of_lt hz.1.2⟩,interior_subset hz.1.1.2 hf⟩
  intro z hz ha
  exact hz.2.resolve_left (fun h => h ha)

end Shock.Fredholm.Continuation
