import Shock.Fredholm.VelocityInverse

/-! Evaluation at one point transfers local graph compactness to velocity compactness. -/
noncomputable section
open Set Filter Topology Metric
open scoped ZeroAtInfty
namespace Shock.Fredholm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma slice_lift (a : Y →L[ℝ] Z) :
    ∃ M : ℝ, ∀ y : Y, ‖y‖ ≤ 1 → ∃ h : Domain a, ‖h‖ ≤ M ∧ val a h 0 = y := by
  obtain ⟨p,hp,hd,he⟩ := plateau 0 zero_lt_one
  have hv := (he 0 (norm_zero.le)).1.self_of_nhds
  have hs : HasCompactSupport p.d := by
    rw [show (p.d : ℝ → ℝ) = deriv p.f from funext fun x => (p.deriv x).deriv.symm]
    exact hp.deriv
  refine ⟨max ‖p.f‖ ‖a‖,fun y hy => ?_⟩
  let h := compactPath (fun x => p.f x • y) (p.f.continuous.smul continuous_const) hp.smul_right
  let k := compactPath (fun x => p.d x • a y) (p.d.continuous.smul continuous_const) hs.smul_right
  have ht : (h,k) ∈ graph a := by
    intro x
    change HasDerivAt (fun t => a (p.f t • y)) (p.d x • a y) x
    simp only [map_smul]
    exact (p.deriv x).smul_const (a y)
  refine ⟨⟨(h,k),ht⟩,?_,?_⟩
  · have hh : ‖h‖ ≤ ‖p.f‖ := sup_le (norm_nonneg _) fun x =>
      (norm_smul_le (p.f x) y).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
        (p.f.norm_coe_le_norm x))
    have hk : ‖k‖ ≤ ‖a‖ := sup_le (norm_nonneg _) fun x =>
      (norm_smul_le (p.d x) (a y)).trans ((mul_le_of_le_one_left (norm_nonneg _) (hd x)).trans
        ((a.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg a) hy)))
    exact max_le_max hh hk
  change p.f 0 • y = y
  rw [hv,one_smul]

lemma slice_compact (a : Y →L[ℝ] Z) (A D : BoundedContinuousFunction ℝ (Y →L[ℝ] Z))
    (hc : LocalCompact a A D) : IsCompactOperator (A 0 - D 0) := by
  obtain ⟨p,hp,_,he⟩ := plateau 0 zero_lt_one
  have hv := (he 0 (norm_zero.le)).1.self_of_nhds
  obtain ⟨M,hM⟩ := slice_lift a
  have hk := (hc p hp).clm_comp (eval (Y := Z) 0)
  let T := (eval (Y := Z) 0).comp (defect a A D p)
  have ht : IsCompactOperator T := hk
  obtain ⟨K,hK,hk'⟩ := ht.image_closedBall_subset_compact (σ₁₂ := RingHom.id ℝ)
    (M₁ := Domain a) (M₂ := Z) (f := T.toLinearMap) M
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (σ₁₂ := RingHom.id ℝ) (M₁ := Y) (M₂ := Z) (A 0 - D 0).toLinearMap zero_lt_one).mpr
      ⟨K,hK,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hy
  obtain ⟨h,hh,he⟩ := hM y hy
  apply hk'
  refine ⟨h,by rwa [mem_closedBall,dist_zero_right],?_⟩
  change defect a A D p h 0 = (A 0 - D 0) y
  rw [defect_apply,hv,one_smul,he]

lemma compact_via_moments (b : LiftTo Y) (J : Y →L[ℝ] Moments) :
    IsCompactOperator (b.comp J) := by
  have h : IsCompactOperator (id : Moments → Moments) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact (h.comp_clm J).clm_comp b

set_option backward.isDefEq.respectTransparency false

private def sliceSpecial := slice_compact (Y := Velocity) (Z := Velocity) transport

theorem velocity_compact (R : ℝ) (f : Velocity) :
    IsCompactOperator ((-L f : VelocityOp) - truncatedLoss R f) := by
  have ht := sliceSpecial
    (shockField 0 (fixed f)) (highField R 0 (fixed f)) (kinetic_local_compact R 0 (fixed f))
  have he : shockField 0 (fixed f) 0 = -L f := by
    change (restoreFlux 0 - L f : VelocityOp) = _
    simp [restoreFlux]
  rw [he] at ht
  exact ht

end Shock.Fredholm
