import Shock.Spaces

/-! Compactness at the two spatial ends and velocity tails. -/
noncomputable section
open Filter Topology Set HardSpheres
open scoped ZeroAtInfty
namespace Shock

theorem real_trichotomy (x : ℕ → ℝ) : ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧
    (Tendsto (x ∘ i) atTop atBot ∨ Tendsto (x ∘ i) atTop atTop ∨
      ∃ y, Tendsto (x ∘ i) atTop (𝓝 y)) := by
  by_cases h : ∀ M, ∃ᶠ n in atTop, M ≤ x n
  · choose i hi hx using fun n : ℕ => frequently_atTop.mp (h n) n
    exact ⟨i, tendsto_atTop_mono hi tendsto_id, Or.inr (Or.inl
      (tendsto_atTop_mono hx tendsto_natCast_atTop_atTop))⟩
  push Not at h
  obtain ⟨M,hM⟩ := h
  by_cases k : ∀ m, ∃ᶠ n in atTop, x n ≤ m
  · choose i hi hx using fun n : ℕ => frequently_atTop.mp (k (-(n:ℝ))) n
    exact ⟨i, tendsto_atTop_mono hi tendsto_id, Or.inl
      (tendsto_atBot_mono hx (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))⟩
  push Not at k
  obtain ⟨m,hm⟩ := k
  have he : ∀ᶠ n in atTop, x n ∈ Icc m M := by
    filter_upwards [hm,hM] with n hn hn'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y,_,i,hi,hx⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  exact ⟨i,hi.tendsto_atTop,Or.inr (Or.inr ⟨y,hx⟩)⟩

/-- Compact even if the trajectory is constant at just one end. -/
theorem compact_ends {B : Type*} [MetricSpace B] {g : ℝ → B} {a b : B}
    (hc : Continuous g) (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) :
    IsCompact (insert a (insert b (range g))) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U ho h
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h (mem_insert _ _))
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨p,hp⟩ := eventually_atBot.1 (ha.eventually ((ho i).mem_nhds hi))
  obtain ⟨q,hq⟩ := eventually_atTop.1 (hb.eventually ((ho j).mem_nhds hj))
  obtain ⟨t,ht⟩ := (isCompact_Icc (a := p) (b := q)).image hc |>.elim_finite_subcover U ho
    (fun y hy => h (by obtain ⟨x,_,rfl⟩ := hy; simp))
  classical
  refine ⟨insert i (insert j t), ?_⟩
  intro y hy
  simp only [mem_iUnion]
  rcases hy with rfl|rfl|⟨x,rfl⟩
  · exact ⟨i,by simp,hi⟩
  · exact ⟨j,by simp,hj⟩
  rcases le_total x p with hxp|hpx
  · exact ⟨i,by simp,hp x hxp⟩
  rcases le_total q x with hqx|hxq
  · exact ⟨j,by simp,hq x hqx⟩
  have ha := ht ⟨x,⟨hpx,hxq⟩,rfl⟩
  simp only [mem_iUnion] at ha
  obtain ⟨k,hk,hx⟩ := ha
  exact ⟨k,by simp [hk],hx⟩

theorem uniform_tails {s : Set Weighted} (hs : IsCompact s)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧
      ∀ g ∈ s, ∀ v, R ≤ E v → |g.val v| ≤ ε := by
  have ht : ∀ᶠ v in cocompact V, ∀ g ∈ s, |g.val v| ≤ ε := by
    apply hs.induction_on (p := fun t => ∀ᶠ v in cocompact V, ∀ g ∈ t, |g.val v| ≤ ε)
    · simp
    · intro u t hut h
      exact h.mono fun v hv g hg => hv g (hut hg)
    · intro u t hu ht
      filter_upwards [hu,ht] with v hv hw g hg
      exact hg.elim (hv g) (hw g)
    intro g _
    refine ⟨Metric.ball g (ε/2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hε)),?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty g.val) _ (half_pos hε)] with v hv f hf
    rw [dist_zero_right,Real.norm_eq_abs] at hv
    have h := (coord_dist f g v).trans_lt (Metric.mem_ball.mp hf)
    exact le_trans (abs_sub_abs_le_abs_sub (f.val v) (g.val v) |>.trans h.le |>
      sub_le_iff_le_add.mp) (by linarith)
  obtain ⟨r,hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0:V)).mp ht
  refine ⟨2+r^2,by positivity,?_⟩
  intro g hg v hv
  apply hr _ g hg
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
  unfold E at hv
  intro h
  nlinarith [norm_nonneg v]

end Shock
