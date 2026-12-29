import Shock.Fredholm.CompactParametrix
import Mathlib.Tactic.Linarith

/-! Gluing by separate parametrices. A partition of unity suffices:
on the left localize the source before inversion, on the right localize
the solution after inversion. -/
noncomputable section
open ContinuousLinearMap Filter Topology
namespace Shock.Fredholm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Near (ε : ℝ) (A : E →L[ℝ] F) : Prop :=
  ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ ‖A-K‖ ≤ ε

variable {ε δ : ℝ} {A B : E →L[ℝ] F}

theorem Near.of_bound (h : ‖A‖ ≤ ε) : Near ε A :=
  ⟨0, isCompactOperator_zero, by rwa [sub_zero]⟩

theorem Near.add (h : Near ε A) (g : Near δ B) : Near (ε+δ) (A+B) := by
  obtain ⟨K,hk,ha⟩ := h
  obtain ⟨J,hj,hb⟩ := g
  refine ⟨K+J,hk.add hj,?_⟩
  rw [show A+B-(K+J) = A-K+(B-J) by abel]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem Near.after (h : Near ε A) (P : F →L[ℝ] G) : Near (‖P‖ * ε) (P.comp A) := by
  obtain ⟨K,hk,ha⟩ := h
  refine ⟨P.comp K,hk.clm_comp P,?_⟩
  rw [← comp_sub]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem Near.before (h : Near ε A) (P : G →L[ℝ] E) : Near (‖P‖ * ε) (A.comp P) := by
  obtain ⟨K,hk,ha⟩ := h
  refine ⟨K.comp P,hk.comp_clm P,?_⟩
  rw [← sub_comp, mul_comm]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

variable [CompleteSpace E] [CompleteSpace F]

theorem perturb_radius (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    ∃ r > 0, ∀ D : X →L[ℝ] X, ‖D - ContinuousLinearMap.id ℝ X‖ < r → D.IsInvertible := by
  have h : (ContinuousLinearMap.id ℝ X).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ X, rfl⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h.eventually_nhds
  exact ⟨r,hr,fun D hd => hs (show D ∈ Metric.ball (ContinuousLinearMap.id ℝ X) r by
    rwa [Metric.mem_ball, dist_eq_norm])⟩

theorem absorb_errors (B : E →L[ℝ] F) :
    ∃ r > 0, ∀ (L R : F →L[ℝ] E) (ε : ℝ), ε < r →
      Near ε (L.comp B - ContinuousLinearMap.id ℝ E) → Near ε (B.comp R - ContinuousLinearMap.id ℝ F) → B.IsFredholm := by
  obtain ⟨d,hd,he⟩ := perturb_radius E
  obtain ⟨b,hb,hf⟩ := perturb_radius F
  refine ⟨min d b, lt_min hd hb, ?_⟩
  rintro L R ε hε ⟨K,hK,hL⟩ ⟨J,hJ,hR⟩
  let U := L.comp B - K
  let V := B.comp R - J
  have hu : U.IsInvertible := he _ (by
    dsimp [U]
    rw [sub_right_comm]
    exact hL.trans_lt (hε.trans_le (min_le_left _ _)))
  have hv : V.IsInvertible := hf _ (by
    dsimp [V]
    rw [sub_right_comm]
    exact hR.trans_lt (hε.trans_le (min_le_right _ _)))
  let P := U.inverse.comp L
  let Q := R.comp V.inverse
  have hP : IsCompactOperator (ContinuousLinearMap.id ℝ E - P.comp B) := by
    have hx : ContinuousLinearMap.id ℝ E - P.comp B = U.inverse.comp (-K) := by
      dsimp only [P]
      rw [← hu.inverse_comp_self, comp_assoc, ← comp_sub]
      simp [U]
    rw [hx]
    exact hK.neg.clm_comp _
  have hQ : IsCompactOperator (ContinuousLinearMap.id ℝ F - B.comp Q) := by
    have hx : ContinuousLinearMap.id ℝ F - B.comp Q = (-J).comp V.inverse := by
      dsimp only [Q]
      rw [← hv.self_comp_inverse, ← comp_assoc, ← sub_comp]
      simp [V]
    rw [hx]
    exact hJ.neg.comp_clm _
  have hPQ : IsCompactOperator (P - Q) := by
    have heq : P - Q = P.comp (ContinuousLinearMap.id ℝ F - B.comp Q) - (ContinuousLinearMap.id ℝ E - P.comp B).comp Q := by
      rw [comp_sub,sub_comp,comp_id,id_comp,comp_assoc P B Q]
      abel
    rw [heq]
    exact (hQ.clm_comp P).sub (hP.comp_clm Q)
  apply isFredholm_of_compact_parametrix B P hP
  rw [show ContinuousLinearMap.id ℝ F - B.comp P = ContinuousLinearMap.id ℝ F - B.comp Q - B.comp (P-Q) by rw [comp_sub]; abel]
  exact hQ.sub (hPQ.clm_comp _)

def Piece (B D : E →L[ℝ] F) (S : E →L[ℝ] E) (T : F →L[ℝ] F) (ε : ℝ) : Prop :=
  Near ε (T.comp B - D.comp S) ∧ Near ε (B.comp S - T.comp D)

omit [CompleteSpace E] [CompleteSpace F] in
theorem Piece.invert {B D : E →L[ℝ] F} {S : E →L[ℝ] E} {T : F →L[ℝ] F}
    (h : Piece B D S T ε) (hi : D.IsInvertible) :
    ∃ L R : F →L[ℝ] E, Near (‖D.inverse‖*ε) (L.comp B - S) ∧
      Near (‖D.inverse‖*ε) (B.comp R - T) := by
  refine ⟨D.inverse.comp T, S.comp D.inverse, ?_, ?_⟩
  · have hL := h.1.after D.inverse
    rwa [comp_sub, ← comp_assoc, ← comp_assoc, hi.inverse_comp_self, id_comp] at hL
  · have hR := h.2.before D.inverse
    rwa [sub_comp, comp_assoc, comp_assoc, hi.self_comp_inverse, comp_id] at hR

/-- The three model operators are fixed before the localization error
is chosen. The compact remainder may change with the requested accuracy. -/
theorem glue_three (B D₁ D₂ D₃ : E →L[ℝ] F)
    (h₁ : D₁.IsInvertible) (h₂ : D₂.IsInvertible) (h₃ : D₃.IsInvertible)
    (patch : ∀ ε > 0, ∃ (S₁ S₂ S₃ : E →L[ℝ] E) (T₁ T₂ T₃ : F →L[ℝ] F),
      S₁ + S₂ + S₃ = ContinuousLinearMap.id ℝ E ∧ T₁ + T₂ + T₃ = ContinuousLinearMap.id ℝ F ∧
      Piece B D₁ S₁ T₁ ε ∧ Piece B D₂ S₂ T₂ ε ∧ Piece B D₃ S₃ T₃ ε) :
    B.IsFredholm := by
  obtain ⟨r,hr,hs⟩ := absorb_errors B
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt hr (‖D₁.inverse‖+‖D₂.inverse‖+‖D₃.inverse‖)
  obtain ⟨S,T,U,X,Y,Z,hS,hT,p,q,w⟩ := patch η hη
  obtain ⟨l,r',hl,hr'⟩ := p.invert h₁
  obtain ⟨m,s,hm,ht⟩ := q.invert h₂
  obtain ⟨n,t,hn,hu⟩ := w.invert h₃
  rw [add_mul, add_mul] at hsmall
  apply hs (l+m+n) (r'+s+t) _ hsmall
  · rw [add_comp,add_comp,← hS,add_sub_add_comm,add_sub_add_comm]
    exact (hl.add hm).add hn
  · rw [comp_add,comp_add,← hT,add_sub_add_comm,add_sub_add_comm]
    exact (hr'.add ht).add hu

end Shock.Fredholm
