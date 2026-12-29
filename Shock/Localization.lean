import Shock.Localization.Residual

/-! Spatial localization for centred hard-sphere shock profiles, Proposition 9.2.

Adapted from the supplied Proposition 9.2 project. The flux correction here
uses all five conserved quantities on the full weighted velocity space.

We use a translated logistic multiplier, equal to 1/2 at the point being
estimated. Its logarithmic derivative is of order m − 1. The error in the
far field can be absorbed, and the rest is suppressed by the multiplier.
-/

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


/-- Pointwise control of the weighted source. The last term has coefficient
small enough to absorb after applying the frozen operator estimate. -/
private lemma sourceControl {C L η A D ε δ s X x r n N : ℝ}
    (hl : 0 < L) (ha : 0 < A) (he : 0 < ε) (hd : 0 < δ)
    (hη : L*η + δ = 1/(2*C)) (hη' : 0 < η)
    (hr : 0 ≤ r) (hglobal : r ≤ A*ε) (hfar : D ≤ ε*(s*x) → r ≤ η*ε)
    (hw : n = window (δ*ε) s X x * r) (hn : n ≤ N) :
    (L*r + δ*ε)*n ≤ L*A^2*ε^2 * Real.exp (δ*D - δ*ε*(s*X)) + ε/(2*C)*N := by
  have hw' := window_pos (δ*ε) s X x
  have hn' : 0 ≤ n := hw.symm ▸ mul_nonneg hw'.le hr
  have hscale : L*(η*ε) + δ*ε = ε/(2*C) := by
    rw [← mul_assoc,← add_mul,hη]
    ring
  rcases le_or_gt D (ε*(s*x)) with hx|hx
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← hscale]
    exact mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left (hfar hx) hl.le) _)
      hn hn' (by positivity)
  have hw₀ : window (δ*ε) s X x ≤ Real.exp (δ*D - δ*ε*(s*X)) := by
    apply (step_exp _ _).trans
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hx.le hd.le]
  rw [add_mul]
  apply add_le_add
  · rw [hw]
    calc
      _ = L * r^2 * window (δ*ε) s X x := by ring
      _ ≤ L * (A*ε)^2 * Real.exp (δ*D - δ*ε*(s*X)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hglobal 2) hl.le)
          hw₀ hw'.le (by positivity)
      _ = _ := by ring
  · rw [← hscale]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) hn hn' (by positivity)

/-- Absorb half the weighted norm, then use the value 1/2 at the centre. -/
private lemma absorb_weight {C b ε d X N H : ℝ}
    (hc : 0 < C) (he : 0 < ε)
    (hn : N ≤ C/ε * (H * ε^2 * Real.exp (b - d*ε*X) + ε/(2*C)*N))
    {u : ℝ} (hu : u/2 ≤ N) :
    u ≤ 4*C*H*Real.exp b*ε * Real.exp (-(d*ε*X)) := by
  rw [sub_eq_add_neg b, Real.exp_add,mul_add,
    show C/ε * (ε/(2*C)*N) = N/2 by field_simp,
    show C/ε * (H * ε^2 * (Real.exp b * Real.exp (-(d*ε*X)))) =
      C * H * Real.exp b * ε * Real.exp (-(d*ε*X)) by field_simp] at hn
  linarith only [hn,hu]

/-- A single pair of constants works for both choices of orientation. -/
theorem oriented {M : ℝ} (hM : 1 < M) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F, shock m F →
      ∀ s f, Facing m s f → ∀ X : ℝ,
        ‖F X - f‖ ≤ C*(m-1)*Real.exp (-(δ*(m-1)*(s*X))) := by
  let b := sonic.liftMoments
  obtain ⟨K,hK,hend⟩ := endControl b sonic.lift_apply M hM
  let δ := 1/(4*K)
  let η := δ/quadCost
  have hL := quadCost_pos
  have hd : 0 < δ := by unfold δ; positivity
  have hη : 0 < η := div_pos hd hL
  have hc : quadCost*η + δ = 1/(2*K) := by
    unfold η δ
    field_simp
    ring
  obtain ⟨A,hA,D,_,hentry⟩ := uniformEntry hη hM
  refine ⟨4*K*(quadCost*A^2)*Real.exp (δ*D),by positivity,δ,hd,?_⟩
  intro m hm F hF s f hf X
  have he := sub_pos.mpr hm.1
  obtain ⟨z,hz,hr⟩ := shockResidual b hm.1 hF hf (mul_pos hd he) X
  have hN : ‖endLine b f z‖ ≤ quadCost*A^2*(m-1)^2 * Real.exp (δ*D - δ*(m-1)*(s*X)) +
      (m-1)/(2*K)*‖position z‖ := by
    refine sup_le (Y := Velocity) (by positivity) fun x => ?_
    obtain ⟨h₁,h₂⟩ := hentry m hm F hF s f hf x
    exact (hr x).trans (sourceControl hL hA he hd hc hη (norm_nonneg (F x - f)) h₁ h₂
      (hz x) (point_le (position z) x))
  have hu : ‖F X - f‖/2 ≤ ‖position z‖ := by
    have hd' := point_le (position z) X
    rw [hz,window_center] at hd'
    linarith only [hd']
  exact absorb_weight hK he
    ((hend m hm f hf.mem z).trans (mul_le_mul_of_nonneg_left hN (by positivity))) hu

end Shock.Fredholm.Localization

namespace Shock
set_option backward.isDefEq.respectTransparency false

/-- Proposition 9.2. Every centred profile converges exponentially to the
corresponding Maxwellian at each end. Both the amplitude bound and the rate
scale with the Mach excess. The norm is the supremum with weight ⟨v⟩⁸. -/
theorem exponential_localization {M : ℝ} (hM : 1 < M) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : Path,
      Profile m F → Phase m F → ∀ x : ℝ,
        (x ≤ 0 → ‖F x - left m‖ ≤ C*(m-1)*Real.exp (-(δ*(m-1)*|x|))) ∧
        (0 ≤ x → ‖F x - right m‖ ≤ C*(m-1)*Real.exp (-(δ*(m-1)*|x|))) := by
  obtain ⟨C,hC,δ,hd,h⟩ := Fredholm.Localization.oriented hM
  refine ⟨C,hC,δ,hd,?_⟩
  intro m hm F hF hp x
  have ht := h m hm F (Assembly.to_shock hm.1 hF hp)
  constructor
  · intro hx
    have hl := ht (-1) _ (.inl ⟨rfl,rfl⟩) x
    rw [neg_one_mul,← abs_of_nonpos hx,← Assembly.left_eq hm.1.le] at hl
    exact hl
  · intro hx
    have hr := ht 1 _ (.inr ⟨rfl,rfl⟩) x
    rw [one_mul,Fredholm.rightGas_eq hm.1.le,← Assembly.right_eq hm.1.le] at hr
    rw [abs_of_nonneg hx]
    exact hr

end Shock
