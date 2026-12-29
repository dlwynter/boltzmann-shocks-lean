import Shock.Spatial
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Normalized spatial derivatives

Write ε = m - 1. We store the stretched derivative ∂ᵧⁿG/(ε n!) at y = εx.
All graph elements thus use the original transport multiplier. At order zero
we allow subtraction of a constant in the subsequent estimates.
-/

noncomputable section
open Filter Topology Set SpatialRegularity
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def denom (ε : ℝ) (n : ℕ) : ℝ := ε^(n+1) * n.factorial

lemma denom_pos {ε : ℝ} (he : 0 < ε) (n : ℕ) : 0 < denom ε n :=
  mul_pos (pow_pos he _) (Nat.cast_pos.mpr (Nat.factorial_pos n))

@[simp] lemma denom_zero (ε : ℝ) : denom ε 0 = ε := by simp [denom]

lemma denom_succ (ε : ℝ) (n : ℕ) :
    denom ε (n+1) = (ε * (n+1 : ℕ)) * denom ε n := by
  unfold denom
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ ε (n+1)]
  ring

lemma denom_split (ε : ℝ) {n j : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) * denom ε j * denom ε (n-j) = ε * denom ε n := by
  have hf : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n-j).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hp : ε^(j+1) * ε^(n-j+1) = ε * ε^(n+1) := by
    rw [← pow_add,show j+1+(n-j+1) = n+1+1 by omega,pow_succ,mul_comm]
  unfold denom
  rw [← hf,← mul_assoc ε (ε^(n+1)),← hp]
  ring

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def u (ε : ℝ) (F : ℝ → X) (n : ℕ) (x : ℝ) : X :=
  (denom ε n)⁻¹ • iteratedDeriv n F x

lemma recover {ε : ℝ} (he : 0 < ε) (F : ℝ → X) (n : ℕ) (x : ℝ) :
    iteratedDeriv n F x = denom ε n • u ε F n x :=
  (smul_inv_smul₀ (denom_pos he n).ne' _).symm

lemma u_deriv {ε : ℝ} (he : 0 < ε) {F : ℝ → X} (hs : ContDiff ℝ ∞ F) (n : ℕ) (x : ℝ) :
    HasDerivAt (u ε F n) ((ε * (n+1 : ℕ)) • u ε F (n+1) x) x := by
  have hd := ((hs.differentiable_iteratedDeriv n
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) x).hasDerivAt).const_smul
    (denom ε n)⁻¹
  rw [← iteratedDeriv_succ,recover he F (n+1),denom_succ,mul_comm (ε * _),
    mul_smul,inv_smul_smul₀ (denom_pos he n).ne'] at hd
  exact hd

lemma u_zero_at_infty {ε k : ℝ} (hk : 0 < k) {F : ℝ → X} (hs : SmoothDecay k F)
    {n : ℕ} (hn : 0 < n) : Tendsto (u ε F n) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hs.2 n hn
  have ht : Tendsto (fun x : ℝ => C * Real.exp (-(k*|x|))) (cocompact ℝ) (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_norm_cocompact_atTop (E := ℝ) |>.const_mul_atTop hk)
    simpa [Function.comp_def,Real.norm_eq_abs] using h.const_mul C
  have hd : Tendsto (iteratedDeriv n F) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero_norm hC ht
  simpa only [smul_zero] using! hd.const_smul (denom ε n)⁻¹

/-- All positive orders are in the transport graph. This step only uses
finiteness of the old decay constants at two consecutive orders. -/
lemma normalized_graph (T : X →L[ℝ] X) {ε k : ℝ} (he : 0 < ε) (hk : 0 < k)
    {F : ℝ → X} (hs : SmoothDecay k F) {n : ℕ} (hn : 0 < n) :
    ∃ z : Domain T, ∀ x, val T z x = u ε F n x := by
  let a := ε * (n+1 : ℕ)
  have hc (j : ℕ) : Continuous (u ε F j) :=
    continuous_iff_continuousAt.mpr fun x => (u_deriv he hs.1 j x).continuousAt
  let H : C₀(ℝ,X) := ⟨⟨_,hc n⟩,u_zero_at_infty hk hs hn⟩
  let P := T.comp (a • ContinuousLinearMap.id ℝ X)
  have ht := (P.continuous.tendsto 0).comp (u_zero_at_infty (ε := ε) hk hs n.succ_pos)
  rw [map_zero] at ht
  let G : C₀(ℝ,X) := ⟨⟨_,P.continuous.comp (hc (n+1))⟩,ht⟩
  have hg : (H,G) ∈ graph T := fun x => clm_derivative T (u_deriv he hs.1 n x)
  exact ⟨⟨_,hg⟩,fun _ => rfl⟩

end

/-- Identification of the second component at consecutive orders. -/
lemma graph_next {ε : ℝ} (he : 0 < ε) {F : BVelocity} (hs : ContDiff ℝ ∞ F)
    {n : ℕ} {z : KineticDomain} (hz : ∀ x, position z x = u ε F n x) (x : ℝ) :
    derivative z x = (ε * (n+1 : ℕ)) • transport (u ε F (n+1) x) := by
  have hd := graph_deriv (Y := Velocity) (Z := Velocity) transport z x
  change HasDerivAt (fun t => transport (position z t)) (derivative z x) x at hd
  simp_rw [hz] at hd
  rw [← map_smul transport]
  exact hd.unique (clm_derivative transport (u_deriv he hs n x))

/-- The normalized quadratic remainder is defined by differentiating the
collision operator on the increment at its base point. -/
def remQ (ε : ℝ) (F : ℝ → Velocity) (n : ℕ) (x : ℝ) : Velocity :=
  (ε * denom ε n)⁻¹ • iteratedDeriv n (fun y => collision (F y - F x)) x

lemma transport_iter {F : BVelocity} (hs : ContDiff ℝ ∞ F) (ht : stationary F)
    (n : ℕ) (x : ℝ) :
    transport (iteratedDeriv (n+1) F x) = iteratedDeriv n (fun y => collision (F y)) x := by
  have hd : deriv (transport ∘ F) = fun y => collision (F y) := funext fun y => (ht y).deriv
  rw [← iter_clm transport hs.contDiffAt,iteratedDeriv_succ',hd]

lemma flux_iter {m : ℝ} {F : BVelocity} (hs : ContDiff ℝ ∞ F) (hF : shock m F)
    {n : ℕ} (hn : 0 < n) (x : ℝ) : flux (iteratedDeriv n F x) = 0 := by
  have hf : flux ∘ F = fun _ => flux (upstream m).M :=
    funext (stationary_flux hF.1.2.2.1 hF.1.1)
  rw [← iter_clm flux hs.contDiffAt,hf,iteratedDeriv_const,ite_eq_right hn.ne']

lemma inc_iter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X} (hs : ContDiff ℝ ∞ F) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    iteratedDeriv n (fun y => F y - F x) x = iteratedDeriv n F x := by
  rw [iteratedDeriv_fun_sub (contDiffAt_infty.mp hs.contDiffAt n) contDiffAt_const,
    iteratedDeriv_const,ite_eq_right hn.ne',sub_zero]

lemma collision_iter {F : BVelocity} (hs : ContDiff ℝ ∞ F) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    iteratedDeriv n (fun y => collision (F y)) x - L (F x) (iteratedDeriv n F x) =
      iteratedDeriv n (fun y => collision (F y - F x)) x := by
  let H := fun y => F y - F x
  have hH : ContDiff ℝ ∞ H := hs.sub contDiff_const
  have hq : ContDiff ℝ ∞ (fun y => collision (F y)) := by
    simp_rw [diagonal_half (X := Velocity) L collision L_diag]
    exact (contDiff_const (c := (1/2:ℝ))).smul ((L.contDiff.comp hs).clm_apply hs)
  have he : (fun y => collision (F y - F x)) =
      fun y => (-collision (F x) + collision (F y)) - (L (F x) ∘ H) y := by
    funext y
    dsimp only [Function.comp_apply,H]
    rw [L_expand,add_sub_cancel]
    abel
  have h' : ContDiff ℝ ∞ (fun y => -collision (F x) + collision (F y)) :=
    contDiff_const.add hq
  rw [he,iteratedDeriv_fun_sub (contDiffAt_infty.mp h'.contDiffAt n)
    (contDiffAt_infty.mp ((L (F x)).contDiff.comp hH).contDiffAt n),
    iteratedDeriv_const_add hn,iter_clm (L (F x)) hH.contDiffAt]
  rw [show iteratedDeriv n H x = iteratedDeriv n F x from inc_iter hs hn x]

/-- Differentiated equation (1). Conservation cancels the flux lift.
There is one factor ε in front of the normalized quadratic source. -/
theorem differentiated (b : Lifting) {ε m : ℝ} (he : 0 < ε) {F : BVelocity}
    (hF : shock m F) (hs : ContDiff ℝ ∞ F) {n : ℕ} (hn : 0 < n)
    {z : KineticDomain} (hz : ∀ x, position z x = u ε F n x) (x : ℝ) :
    kinetic (shockField b F) z x = ε • remQ ε F n x := by
  have hg : derivative z x = (denom ε n)⁻¹ • transport (iteratedDeriv (n+1) F x) := by
    rw [graph_next he hs hz]
    unfold u
    rw [map_smul transport,smul_smul,denom_succ,
      mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by positivity : ε * (n+1 : ℕ) ≠ 0),mul_one]
  have hcancel : ε * (ε * denom ε n)⁻¹ = (denom ε n)⁻¹ := by
    rw [mul_inv_rev,mul_left_comm,mul_inv_cancel₀ he.ne',mul_one]
  rw [kinetic_apply,hg,transport_iter hs hF.1.2.2.1,hz]
  unfold u remQ
  rw [map_smul flux,flux_iter hs hF hn,smul_zero,map_zero,zero_sub,map_smul (L (F x)),
    ← sub_eq_add_neg,← smul_sub,collision_iter hs hn,smul_smul,hcancel]

end Shock.Fredholm.Gevrey
