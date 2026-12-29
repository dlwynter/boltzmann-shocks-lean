import Shock.Fredholm.Projection

/-! A norm-compact set of compact operators has a common compact output envelope. -/
noncomputable section
open Set Metric Filter Topology
namespace Shock.Fredholm
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in
lemma ends_envelope (F : BPath X) {f g : X} (P : X → Prop)
    (hm : Tendsto F atBot (𝓝 f)) (hp : Tendsto F atTop (𝓝 g))
    (hf : P f) (hg : P g) (ha : ∀ x, P (F x)) :
    ∃ K : Set X, IsCompact K ∧ (∀ k ∈ K, P k) ∧ ∀ x, F x ∈ K := by
  have ht : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have h₁ := (hm.comp (tendsto_neg_atTop_atBot.comp ht)).isCompact_insert_range_of_cocompact
    (F.continuous.comp continuous_norm.neg)
  have h₂ := (hp.comp ht).isCompact_insert_range_of_cocompact (F.continuous.comp continuous_norm)
  refine ⟨_,h₁.union h₂,?_,?_⟩
  · rintro k ((rfl|⟨x,rfl⟩)|(rfl|⟨x,rfl⟩))
    · exact hf
    · exact ha _
    · exact hg
    · exact ha _
  intro x
  rcases le_total x 0 with hx|hx
  · exact Or.inl (Or.inr ⟨x,by simp [abs_of_nonpos hx]⟩)
  exact Or.inr (Or.inr ⟨x,by simp [abs_of_nonneg hx]⟩)

lemma unit_output (T : X →L[ℝ] Y) (h : IsCompactOperator T) :
    IsCompact (closure (T '' closedBall 0 1)) :=
  h.isCompact_closure_image_closedBall (σ₁₂ := RingHom.id ℝ) (M₁ := X) (M₂ := Y)
    (f := T.toLinearMap) 1

theorem collective [CompleteSpace Y] {K : Set (X →L[ℝ] Y)} (hk : IsCompact K)
    (hc : ∀ A ∈ K, IsCompactOperator A) :
    ∃ H : Set Y, IsCompact H ∧ ∀ A ∈ K, ∀ x, ‖x‖ ≤ 1 → A x ∈ H := by
  let S := {y : Y | ∃ A ∈ K, ∃ x, ‖x‖ ≤ 1 ∧ A x = y}
  refine ⟨closure S,?_,fun A hA x hx => subset_closure ⟨A,hA,x,hx,rfl⟩⟩
  suffices TotallyBounded S from this.closure.isCompact_of_isClosed isClosed_closure
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨D,hd,hD,hk'⟩ := hk.finite_cover_balls (half_pos he)
  have ht := hD.isCompact_biUnion (f := fun A : X →L[ℝ] Y => closure (A '' closedBall 0 1))
    (fun A hA => unit_output A (hc A (hd hA)))
  obtain ⟨E,_,hE,he'⟩ := ht.finite_cover_balls (half_pos he)
  refine ⟨E,hE,?_⟩
  rintro _ ⟨A,hA,x,hx,rfl⟩
  obtain ⟨B,hB,hAB⟩ := mem_iUnion₂.mp (hk' hA)
  have hm : B x ∈ closure (B '' closedBall 0 1) :=
    subset_closure ⟨x,by rwa [mem_closedBall,dist_zero_right],rfl⟩
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (he' (mem_biUnion hB hm))
  apply mem_biUnion hz
  have hl : dist (A x) (B x) < ε / 2 := by
    rw [mem_ball,dist_eq_norm] at hAB
    rw [dist_eq_norm]
    exact ((A-B).le_opNorm x).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hAB)
  rw [mem_ball] at h ⊢
  exact (dist_triangle _ (B x) _).trans_lt ((add_lt_add hl h).trans_eq (add_halves _))

def onTransport (a : X →L[ℝ] X) : Endomorphism (Endomorphism X) :=
  (ContinuousLinearMap.compL ℝ X X X).flip a

lemma correction_envelope [CompleteSpace X] (a : X →L[ℝ] X)
    (C : Field X) {U V : Endomorphism X} (hm : Tendsto C atBot (𝓝 U))
    (hp : Tendsto C atTop (𝓝 V)) (hu : IsCompactOperator U) (hv : IsCompactOperator V)
    (hc : ∀ t, IsCompactOperator (C t)) :
    ∃ H : Set X, IsCompact H ∧ ∀ t, ∀ x, ‖x‖ ≤ 1 → (-onTransport a (C t)) x ∈ H := by
  obtain ⟨K,hk,hK,ha⟩ := ends_envelope C (fun A => IsCompactOperator A) hm hp hu hv hc
  have hh := hk.image (f := fun A => -onTransport a A) (onTransport a).continuous.neg
  obtain ⟨H,hH,ho⟩ := collective hh (by
    rintro _ ⟨A,hA,rfl⟩
    exact ((hK A hA).comp_clm a).neg)
  exact ⟨H,hH,fun t => ho _ ⟨C t,ha t,rfl⟩⟩

lemma compact_rank_one (ℓ : Functional X) (d : Y) : IsCompactOperator (ℓ.smulRight d) := by
  have h : IsCompactOperator (id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact (h.comp_clm ℓ).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight d)

end Shock.Fredholm
