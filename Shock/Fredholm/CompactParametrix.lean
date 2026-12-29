module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # The compact-parametrix criterion for real Banach spaces

This supplies the compact-remainder bridge to Mathlib's Fredholm theory.
Adapted from the supplied BGK.CompactParametrix.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm
open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem finiteDimensional_ker_of_compact_left_parametrix (A : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hK : IsCompactOperator (ContinuousLinearMap.id ℝ E - B.comp A)) :
    FiniteDimensional ℝ A.ker := by
  let K := ContinuousLinearMap.id ℝ E - B.comp A
  have hval (x : A.ker) : K x = x := by
    change (x : E) - B (A x) = x
    rw [show A x = 0 from x.property, map_zero, sub_zero]
  have hm (x : A.ker) : K x ∈ A.ker := by rw [hval]; exact x.property
  have hc := (hK.comp_clm A.ker.subtypeL).codRestrict hm A.isClosed_ker
  have he : Set.codRestrict (fun x : A.ker => K x) A.ker hm = (id : A.ker → A.ker) := by
    funext x
    exact Subtype.ext (hval x)
  change IsCompactOperator (Set.codRestrict (fun x : A.ker => K x) A.ker hm) at hc
  rw [he] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

/-- A compact left remainder gives a lower bound on every closed subspace
which meets the kernel only at zero. -/
theorem antilipschitz_of_compact_left_parametrix (A : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hK : IsCompactOperator (ContinuousLinearMap.id ℝ E - B.comp A))
    (N : Submodule ℝ E) (hN : IsClosed (N : Set E)) (hker : Disjoint A.ker N) :
    ∃ C, AntilipschitzWith C (A.domRestrict N) := by
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! h
  have hsmall : ∀ ε > 0, ∃ x : N, ‖x‖ = 1 ∧ ‖A x‖ < ε := by
    intro ε hε
    obtain ⟨x, hx⟩ := h ε hε
    have hxne : x ≠ 0 := by intro hz; simpa [hz] using hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    · change ‖A (‖x‖⁻¹ • (x : E))‖ < ε
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn]
      calc
        _ < ‖x‖⁻¹ * (ε * ‖x‖) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hxn)
        _ = ε := by field_simp
  obtain ⟨φ, _, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hxnorm hxsmall using fun k : ℕ => hsmall (φ k) (hφpos k)
  have hAx : Tendsto (fun k => A (x k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hxsmall k).le) hφ
  let K := ContinuousLinearMap.id ℝ E - B.comp A
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨y, _, ψ, hψ, hKy⟩ := hS.tendsto_subseq
    (fun k => hKS ⟨(x k : E), by rw [Metric.mem_closedBall, dist_zero_right]; change ‖x k‖ ≤ 1; rw [hxnorm k], rfl⟩)
  have hBA : Tendsto (fun k => B (A (x (ψ k)))) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (B.continuous.tendsto 0).comp (hAx.comp hψ.tendsto_atTop)
  have hxy : Tendsto (fun k => (x (ψ k) : E)) atTop (𝓝 y) := by
    have hh : Tendsto (fun k => (x (ψ k) : E) - B (A (x (ψ k))) + B (A (x (ψ k))))
        atTop (𝓝 (y + 0)) := hKy.add hBA
    simpa only [sub_add_cancel, add_zero] using hh
  have hyN : y ∈ N := hN.mem_of_tendsto hxy (Eventually.of_forall fun k => (x (ψ k)).property)
  have hyker : A y = 0 := tendsto_nhds_unique ((A.continuous.tendsto y).comp hxy)
    (hAx.comp hψ.tendsto_atTop)
  have hyzero : y = 0 := (Submodule.disjoint_def.mp hker) y hyker hyN
  have hnorm : ‖y‖ = 1 := tendsto_nhds_unique hxy.norm (by
    simpa only [show (fun k => ‖(x (ψ k) : E)‖) = (fun _ : ℕ => (1 : ℝ)) from
      funext fun k => hxnorm (ψ k)] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  simpa [hyzero] using hnorm

variable [CompleteSpace E] [CompleteSpace F]

theorem isClosed_range_of_compact_left_parametrix (A : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hK : IsCompactOperator (ContinuousLinearMap.id ℝ E - B.comp A)) :
    IsClosed (A.range : Set F) := by
  letI := finiteDimensional_ker_of_compact_left_parametrix A B hK
  obtain ⟨N, hN, hcompl⟩ := (Submodule.ClosedComplemented.of_finiteDimensional A.ker).exists_isClosed_isCompl
  letI : CompleteSpace N := hN.isComplete.completeSpace_coe
  obtain ⟨C, hC⟩ := antilipschitz_of_compact_left_parametrix A B hK N hN hcompl.disjoint
  have hc := (hC.isClosedEmbedding (A.domRestrict N).uniformContinuous).isClosed_range
  have he : A.range = (A.domRestrict N).range := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ A.ker ⊔ N := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨v, hv⟩, ?_⟩
      change A v = A x
      rw [← huv, map_add, show A u = 0 from hu, zero_add]
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [he]
  exact hc

/-- A compact right remainder makes the quotient by a closed range finite
 dimensional: the quotient map itself is compact and open. -/
theorem finiteDimensional_coker_of_compact_right_parametrix (A : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hR : IsCompactOperator (ContinuousLinearMap.id ℝ F - A.comp B))
    (hc : IsClosed (A.range : Set F)) : FiniteDimensional ℝ (F ⧸ A.range) := by
  letI : IsClosed (A.range : Set F) := hc
  let q := A.range.mkQL
  have he : q.comp (ContinuousLinearMap.id ℝ F - A.comp B) = q := by
    apply ContinuousLinearMap.ext
    intro y
    change q (y - A (B y)) = q y
    rw [map_sub]
    have hz : q (A (B y)) = 0 := (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨B y, rfl⟩
    rw [hz, sub_zero]
  have hq : IsCompactOperator q := by
    have hh := hR.clm_comp q
    change IsCompactOperator (q.comp (ContinuousLinearMap.id ℝ F - A.comp B)) at hh
    rwa [he] at hh
  have hsurj : Function.Surjective q := Submodule.mkQ_surjective A.range
  have hopen : IsOpenMap q := A.range.isOpenMap_mkQ
  obtain ⟨S, hS, hSq⟩ := hq
  have hS0 : S ∈ 𝓝 (0 : F ⧸ A.range) := by
    have hh := hopen.image_mem_nhds hSq
    simpa only [map_zero, image_preimage_eq S hsurj] using hh
  exact FiniteDimensional.of_isCompactOperator_id ⟨S, hS, hS0⟩

/-- Atkinson's compact-parametrix criterion, with every functional-analytic
hypothesis proved from the two compact spatial remainders. -/
theorem isFredholm_of_compact_parametrix (A : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hL : IsCompactOperator (ContinuousLinearMap.id ℝ E - B.comp A))
    (hR : IsCompactOperator (ContinuousLinearMap.id ℝ F - A.comp B)) :
    A.IsFredholm := by
  have hclosed := isClosed_range_of_compact_left_parametrix A B hL
  have hfinite := finiteDimensional_ker_of_compact_left_parametrix A B hL
  letI : FiniteDimensional ℝ A.ker := hfinite
  have hstrict : IsStrictMap A := by
    letI : CompleteSpace A.range := hclosed.completeSpace_coe
    rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
    exact A.rangeRestrict.isQuotientMap (by
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩)
  exact ⟨hstrict, hclosed, hfinite,
    finiteDimensional_coker_of_compact_right_parametrix A B hR hclosed,
    Submodule.ClosedComplemented.of_finiteDimensional A.ker⟩

end Shock.Fredholm
