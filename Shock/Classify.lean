import Shock.Recenter

/-! A translated limit with nonconstant entropy has only the incoming
Maxwellian at minus infinity and only the outgoing one at plus infinity. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {M b : ℝ} {m : ℕ → ℝ} {F : ℕ → Path} {G : Path}

theorem LocalLimit.entire (hl : LocalLimit F G) (hw : UniformWeight8 M)
    (he : UniformHolder M) (hs : SecondLaw) (hm : ∀ n, m n ∈ Icc 1 M)
    (hf : ∀ n, Profile (m n) (F n)) (hb : Tendsto m atTop (𝓝 b)) (hq : Equation G)
    (hn : Nonnegative G) : Entire b G := by
  have ht := hl.trapped hs hf hb
  have hu := hs _ hq hn
  have hc := hl.fluxes (fun n => (hf n).toSigned) hb
  have hr := hu.rigid hn hc
  refine ⟨hq,hn,hc,hu,?_,hr⟩
  by_cases H : ∀ x, entropyFlux (G x) = entropyFlux (G 0)
  · exact (hr H).imp_right Or.inl
  have hh (E : ℝ) (h : ∀ x, entropyFlux (G x) = E) : False :=
    H (fun x => (h x).trans (h 0).symm)
  have hm' : 1 ≤ b := (isClosed_Icc.mem_of_tendsto hb (Eventually.of_forall hm)).1
  have h₁ : 1 < b := by
    apply hm'.lt_of_ne
    rintro rfl
    exact hh _ fun x => le_antisymm (ht x).2 (by simpa using (ht x).1)
  have hsup : BddAbove (range (entropyFlux ∘ G)) :=
    ⟨entropyFlux (left b),by rintro _ ⟨x,rfl⟩; exact (ht x).2⟩
  have hinf : BddBelow (range (entropyFlux ∘ G)) :=
    ⟨entropyFlux (right b),by rintro _ ⟨x,rfl⟩; exact (ht x).1⟩
  have hbot := tendsto_atBot_ciSup hu.antitone hsup
  have htop := tendsto_atTop_ciInf hu.antitone hinf
  refine Or.inr (Or.inr ⟨h₁,?_,?_⟩)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra! h
    obtain ⟨a,ha,ha'⟩ := exists_seq_forall_of_frequently h
    obtain ⟨j,K,hj,hq',hn',hc',hk⟩ := hl.recenter hw he hm hf hb a
    have hz (y) : entropyFlux (K y) = ⨆ x, entropyFlux (G x) :=
      tendsto_nhds_unique ((continuous_entropyFlux.tendsto _).comp (hk y))
        (hbot.comp (tendsto_atBot_add_const_right _ y (ha.comp hj.tendsto_atTop)))
    rcases (hs _ hq' hn').rigid hn' hc' (fun y => (hz y).trans (hz 0).symm) with hx|hx
    · have hd := hk 0
      simp only [add_zero,hx] at hd
      obtain ⟨n,h⟩ := (Metric.tendsto_nhds.mp hd _ hε).exists
      exact h.not_ge (ha' (j n))
    apply hh (entropyFlux (right b))
    intro x
    refine le_antisymm ?_ (ht x).1
    rw [← hx 0,hz]
    exact le_ciSup hsup x
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_seq_forall_of_frequently h
  obtain ⟨j,K,hj,hq',hn',hc',hk⟩ := hl.recenter hw he hm hf hb a
  have hz (y) : entropyFlux (K y) = ⨅ x, entropyFlux (G x) :=
    tendsto_nhds_unique ((continuous_entropyFlux.tendsto _).comp (hk y))
      (htop.comp (tendsto_atTop_add_const_right _ y (ha.comp hj.tendsto_atTop)))
  rcases (hs _ hq' hn').rigid hn' hc' (fun y => (hz y).trans (hz 0).symm) with hx|hx
  · apply hh (entropyFlux (left b))
    intro x
    refine le_antisymm (ht x).2 ?_
    rw [← hx 0,hz]
    exact ciInf_le hinf x
  have hd := hk 0
  simp only [add_zero,hx] at hd
  obtain ⟨n,h⟩ := (Metric.tendsto_nhds.mp hd _ hε).exists
  exact h.not_ge (ha' (j n))

theorem UniformWeight8.compactness (hw : UniformWeight8 M) (he : UniformHolder M)
    (hs : SecondLaw) : LocalProfileCompactness M := by
  intro m F a hm hf
  obtain ⟨i,b,G,hi,hb,ht,hl,hq,hn⟩ := extract_solutions hw hw.tails he hm hf a
  exact ⟨i,b,G,hi,hb,ht,hl,hl.entire hw he hs (fun n => hm (i n))
    (fun n => (hf (i n)).translate _) ht hq hn⟩

theorem UniformMoments.compactness (hm : UniformMoments M) (he : UniformHolder M)
    (hs : SecondLaw) : LocalProfileCompactness M :=
  (hm.weight_of_holder he).compactness he hs

end Shock
