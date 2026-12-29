import Shock.Squeeze

/-! Upgrading local convergence to uniform convergence on the line. -/
noncomputable section
open Filter Topology Set HardSpheres
open scoped ZeroAtInfty
namespace Shock
variable {M b : ℝ} {m : ℕ → ℝ} {F : ℕ → Path} {G : Path}

private theorem uniform_of_moving_points
    (h : ∀ (i : ℕ → ℕ), Tendsto i atTop atTop → ∀ x : ℕ → ℝ,
      ∃ j : ℕ → ℕ, Tendsto (fun n => dist (G (x (j n))) (F (i (j n)) (x (j n)))) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 G) := by
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε he
  by_contra! hn
  obtain ⟨i,hi,hx⟩ := exists_seq_forall_of_frequently hn
  choose x hx using hx
  obtain ⟨j,hj⟩ := h i hi x
  exact he.not_ge (ge_of_tendsto' hj fun n => hx (j n))

theorem LocalProfileCompactness.sonic_limit (h : LocalProfileCompactness M) : SonicLimit M := by
  intro m F hm hf hb
  apply uniform_of_moving_points
  intro i hi x
  obtain ⟨j,H,_,hH,hj⟩ := h.extract (fun n => hm (i n)) (fun n => hf (i n)) (hb.comp hi) x
  have ht := hj 0
  simp only [add_zero,hH.sonic_eq] at ht
  refine ⟨j,?_⟩
  simpa only [dist_self] using! (tendsto_const_nhds (x := left 1)).dist ht

theorem LocalProfileCompactness.global_limit (h : LocalProfileCompactness M)
    (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n))
    (hb : Tendsto m atTop (𝓝 b)) (hL : LocalLimit F G) (hg : Profile b G) (hG : Entire b G) :
    Tendsto F atTop (𝓝 G) := by
  apply uniform_of_moving_points
  intro i hi x
  obtain ⟨j,hj,hx⟩ := real_trichotomy x
  have hij := hi.comp hj
  have hc := hL.subseq hij
  obtain ⟨k,H,hk,hH,ht⟩ := h.extract (fun n => hm ((i ∘ j) n))
    (fun n => hf ((i ∘ j) n)) (hb.comp hij) (x ∘ j)
  have hl := hc.subseq hk.tendsto_atTop
  have hp := hij.comp hk.tendsto_atTop
  refine ⟨j ∘ k,?_⟩
  rcases hx with hx|hx|⟨y,hy⟩
  · have hd := hx.comp hk.tendsto_atTop
    have he := squeeze_left h (fun n => hm (((i ∘ j) ∘ k) n))
      (fun n => hf (((i ∘ j) ∘ k) n)) (hb.comp hp) hl hg hG hd hH ht 0
    have hv := ht 0
    simp only [add_zero,he] at hv
    simpa only [dist_self] using! (hg.upstream.comp hd).dist hv
  · have hd := hx.comp hk.tendsto_atTop
    have he := squeeze_right h (fun n => hm (((i ∘ j) ∘ k) n))
      (fun n => hf (((i ∘ j) ∘ k) n)) (hb.comp hp) hl hg hG hd hH ht 0
    have hv := ht 0
    simp only [add_zero,he] at hv
    simpa only [dist_self] using! (hg.downstream.comp hd).dist hv
  · have hd := hy.comp hk.tendsto_atTop
    have hv := hl.tendsto_comp G.continuous.continuousAt hd
    simpa only [dist_self] using! ((G.continuous.tendsto _).comp hd).dist hv

theorem phase_limit (hp : ∀ n, Phase (m n) (F n)) (hb : Tendsto m atTop (𝓝 b))
    (hL : LocalLimit F G) : Phase b G := by
  have ht := (continuous_density.tendsto _).comp (hL.point 0)
  have hc : Continuous (fun t => (1 + compression t)/2) := by fun_prop
  exact tendsto_nhds_unique ht (((hc.tendsto b).comp hb).congr'
    (Eventually.of_forall fun n => (hp n).symm))

theorem LocalProfileCompactness.phased_subsequence (h : LocalProfileCompactness M)
    (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n)) (hp : ∀ n, Phase (m n) (F n)) :
    ∃ (i : ℕ → ℕ) (b : ℝ) (G : Path), StrictMono i ∧ b ∈ Icc 1 M ∧
      Profile b G ∧ Phase b G ∧ Tendsto (m ∘ i) atTop (𝓝 b) ∧ Tendsto (F ∘ i) atTop (𝓝 G) := by
  obtain ⟨i,b,G,hi,hb,ht,hL,hG⟩ := h m F (fun _ => 0) hm hf
  have hz (f : Path) : translate f 0 = f := BoundedContinuousFunction.ext fun x => by
    change f (0 + x) = f x
    rw [zero_add]
  simp only [hz] at hL
  have hP := phase_limit (F := F ∘ i) (fun n => hp (i n)) ht hL
  have hg := hG.profile_of_phase hb.1 hP
  exact ⟨i,b,G,hi,hb,hg,hP,ht,h.global_limit (fun n => hm (i n))
    (fun n => hf (i n)) ht hL hg hG⟩

/-- Compactness of the entire set, not just relative compactness of a branch. -/
theorem LocalProfileCompactness.isCompact_phased_profiles (h : LocalProfileCompactness M) :
    IsCompact (phasedProfiles M) := by
  rw [isCompact_iff_isSeqCompact]
  intro p hp
  let m (n : ℕ) := (p n).1
  let F (n : ℕ) := reconstruct (m n) (p n).2
  obtain ⟨i,b,G,hi,hb,hg,hP,ht,hf⟩ := h.phased_subsequence (F := F) (m := m)
    (fun n => (hp n).1) (fun n => (hp n).2.1) (fun n => (hp n).2.2)
  obtain ⟨d,hd⟩ := hg.toSigned.deviation
  refine ⟨(b,d),⟨hb,hd.symm ▸ hg,hd.symm ▸ hP⟩,i,hi,?_⟩
  have hc := hf.sub ((continuous_reference.tendsto b).comp ht)
  have he (a : ℝ) (u : Deviation) : reconstruct a u - reference a = u.toBCF :=
    add_sub_cancel_left _ _
  rw [← hd,he] at hc
  change Tendsto (fun n => reconstruct (m (i n)) (p (i n)).2 - reference (m (i n))) _ _ at hc
  simp only [he] at hc
  have hd' : Tendsto (fun n => (p (i n)).2) atTop (𝓝 d) :=
    ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hc)
  exact ht.prodMk_nhds hd'

end Shock
