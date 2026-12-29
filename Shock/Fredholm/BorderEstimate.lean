import Shock.Fredholm.SmallPerturbation
import Shock.Fredholm.TriangleBound

/-! Quantitative inversion at a path close to the sonic gas. -/
noncomputable section
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def pathPerp (b : Lifting) : PathOp := ContinuousLinearMap.id ℝ _ - sourcePath.comp (ac b)
def errorSize (b : Lifting) (k ρ η : ℝ) :=
  ‖pathPerp b‖ * ρ + ‖sourcePath‖ * (η*‖amp b‖) + (η/k)*‖amp b‖

lemma leftover_bound (b : Lifting) {k ρ η : ℝ} (hk : 0 < k)
    (R : PathOp) (hr : ‖R‖ ≤ ρ) (he : ‖discrepancy b k R‖ ≤ η) (v : KineticPath) :
    dataSize b k (leftover b k R v) 0 ≤ errorSize b k ρ η * ‖v‖ := by
  let u := discrepancy b k R (amp b v)
  have hu : ‖u‖ ≤ η*‖amp b‖*‖v‖ := by
    rw [mul_assoc]
    exact ((discrepancy b k R).le_of_opNorm_le he _).trans
      (mul_le_mul_of_nonneg_left ((amp b).le_opNorm _) ((norm_nonneg _).trans he))
  have h₁ : ‖leftover b k R v‖ ≤ (‖pathPerp b‖*ρ + ‖sourcePath‖*(η*‖amp b‖))*‖v‖ := by
    rw [leftover_apply]
    change ‖pathPerp b (R v) + sourcePath u‖ ≤ _
    rw [add_mul,mul_assoc,mul_assoc ‖sourcePath‖]
    exact (norm_add_le _ _).trans (add_le_add
      (((pathPerp b).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (R.le_of_opNorm_le hr _) (norm_nonneg _)))
      ((sourcePath.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))))
  unfold dataSize errorSize
  rw [abs_zero,zero_add,ac_leftover,add_mul]
  refine add_le_add h₁ ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hu hk.le

abbrev adjusted (b : Lifting) (R : PathOp) : GraphMap := sonicLine b - R.comp position

lemma position_injective : Function.Injective position := by
  intro x y he
  refine Subtype.ext (Prod.ext he (ZeroAtInftyContinuousMap.ext fun t => ?_))
  have hd : HasDerivAt (fun z => transport (position x z)) (derivative x t) t := x.property t
  rw [he] at hd
  exact hd.unique (y.property t)

private def borderStep := small_border (G := KineticDomain) (X := KineticPath) position
  position_injective phaseOnGraph

theorem bordered_estimate (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {k H ρ η : ℝ} (hk : 0 < k) (hh : 0 ≤ H) (R : PathOp)
    (hr : ‖R‖ ≤ ρ) (hρ : ρ ≤ H*k) (he : ‖discrepancy b k R‖ ≤ η)
    (hs : triConstant b H * errorSize b k ρ η ≤ 1/2) :
    ((adjusted b R).prod phaseOnGraph).IsInvertible ∧
    ∀ h, ‖position h‖ ≤ 2*triConstant b H * dataSize b k (adjusted b R h) (phaseOnGraph h) := by
  have ht := triangle_bound b hb hk hh R (hr.trans hρ)
  have hc := (triConstant_pos b hh).le
  have hsmall (v : KineticPath) :
      triConstant b H * dataSize b k (leftover b k R v) 0 ≤ 1/2 * ‖v‖ :=
    (mul_le_mul_of_nonneg_left (leftover_bound b hk R hr he v) hc).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  constructor
  · refine borderStep (adjusted b R)
      (triangle b k R) (leftover b k R) ?_ (triangle_onto b k R hb hk) ?_
    · intro h
      rw [triangle_sub]
      rfl
    intro h v hf hp
    have h₁ := ht h
    rw [hf,hp] at h₁
    exact h₁.trans (hsmall v)
  · intro h
    have hd : triangle b k R h = adjusted b R h + leftover b k R (position h) :=
      sub_eq_iff_eq_add.mp (triangle_sub b k R h)
    have h₁ := ht h
    rw [hd] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (dataSize_subadd b hk _ _ _) hc)
    linarith only [h₂,hsmall (position h)]

end Shock.Fredholm
