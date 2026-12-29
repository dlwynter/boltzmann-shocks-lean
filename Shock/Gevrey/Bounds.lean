import Shock.Gevrey.Pair
import Shock.Gevrey.Majorant
import Shock.Gevrey.Weighted

/-!
# From a recovery estimate to factorial bounds

The constants are chosen before the profile in `factorial_bounds`. For
analyticity we use it with just one profile, via its split inverse.
-/

noncomputable section
open Set SpatialRegularity Real
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The weighted estimate on the normalized line equation. -/
def EndEstimate (b : Lifting) (m : ℝ) (F : BVelocity) (δ H : ℝ) : Prop :=
  ∀ z : KineticDomain, ∀ U : ℝ, 0 ≤ U →
    (∀ x, ‖kinetic (shockField b F) z x‖ ≤ (m-1)*U*exp (-(δ*(m-1)*|x|))) →
    ∀ x, ‖position z x‖ ≤ H*(‖position z‖ + U)*exp (-(δ*(m-1)*|x|))

/-- Weighted velocity-space estimate before evaluation at individual velocities. -/
def Bounds (F : ℝ → Velocity) (m C A δ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x,
    ‖iteratedDeriv n F x‖ ≤ C * n.factorial * (A*(m-1))^n * (m-1) *
      exp (-(δ*(m-1)*|x|))

private lemma induction_bound {K H d U : ℝ} (hK : 0 < K) (hH : 0 < H)
    (hd : 0 ≤ d) (hU : 0 ≤ U) :
    K*(d+U) ≤ (K+H*(K+1))*(d+U) ∧
    H*(K*(d+U)+U) ≤ (K+H*(K+1))*(d+U) := by
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  linarith only [show 0 ≤ H*d by positivity,show 0 ≤ K*(d+U) by positivity]

/-- Strong induction puts the exponential weight on the normalized
derivative and retains the data for recovery at the following order. -/
private theorem normalized_bounds {b : Lifting} {m k δ H K d₀ : ℝ} (he : 0 < m-1)
    (hk : 0 < k) (hδ : 0 < δ) (hH : 0 < H) (hK : 0 < K)
    {F : BVelocity} (hF : shock m F) (hs : SmoothDecay k F)
    (hr : Recovers b m F d₀ K) (hw : EndEstimate b m F δ H)
    {D : ℕ → ℝ} (h₀ : D 0 = d₀) (hD : ∀ j, 0 ≤ D j)
    (hstep : ∀ n, (K+H*(K+1)) * (D n + ‖q‖ * quadraticSum D (n+1)) ≤ D (n+1)) :
    ∀ n : ℕ, 0 < n → ∀ x, ‖u (m-1) F n x‖ ≤ D n * exp (-(δ*(m-1)*|x|)) := by
  obtain ⟨P,hmono,hbase,hrec⟩ := hr
  have hweight (x : ℝ) : exp (-(δ*(m-1)*|x|)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  suffices ∀ n, P n (D n) ∧
      (0 < n → ∀ x, ‖u (m-1) F n x‖ ≤ D n * exp (-(δ*(m-1)*|x|))) from fun n => (this n).2
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => exact ⟨h₀.symm ▸ hbase,fun h => (Nat.lt_irrefl 0 h).elim⟩
    | succ n =>
      let U := ‖q‖ * quadraticSum D (n+1)
      have hU : 0 ≤ U := mul_nonneg (norm_nonneg q) (quadraticSum_nonneg hD _)
      obtain ⟨z,hz⟩ := normalized_graph (X := Velocity) transport he hk hs n.succ_pos
      have hsrc (x : ℝ) : ‖kinetic (shockField b F) z x‖ ≤
          (m-1)*U*exp (-(δ*(m-1)*|x|)) := by
        rw [differentiated b he hF hs.1 n.succ_pos hz,norm_smul,Real.norm_of_nonneg he.le,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (quadratic he (exp_pos _).le (hweight x) hs.1
            (fun i hi hi' => (ih i hi').2 hi x)) he.le
      have hplain : ‖kinetic (shockField b F) z‖ ≤ (m-1)*U :=
        sup_le (by positivity) fun x => (hsrc x).trans
          (mul_le_of_le_one_right (by positivity) (hweight x))
      obtain ⟨hpos,hnext⟩ := hrec n (D n) U (hD n) hU (ih n n.lt_succ_self).1 z hz hplain
      obtain ⟨h₁,h₂⟩ := induction_bound hK hH (hD n) hU
      refine ⟨hmono _ _ _ hnext (h₁.trans (hstep n)),fun _ x => ?_⟩
      change ∀ t, position z t = u (m-1) F (n+1) t at hz
      rw [← hz]
      exact (hw z U hU hsrc x).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (add_le_add hpos le_rfl) hH.le).trans
          (h₂.trans (hstep n))) (exp_pos _).le)

/-- Quantitative conclusion for every profile with the specified constants.
The old qualitative decay rate k may be arbitrary and positive. -/
theorem factorial_bounds (b : Lifting) {d₀ K H δ : ℝ} (hd : 0 < d₀) (hK : 0 < K)
    (hH : 0 < H) (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ m : ℝ, 1 < m → ∀ F : BVelocity, shock m F →
      (∃ k > (0:ℝ), SmoothDecay k F) → Recovers b m F d₀ K → EndEstimate b m F δ H →
        Bounds F m C A δ := by
  obtain ⟨C,hC,A,hA,D,h₀,hD,hstep,hgeom⟩ := factorial_majorant (Q := ‖q‖) hd
    (by positivity : 0 < K+H*(K+1))
  refine ⟨C,hC,A,hA,?_⟩
  rintro m hm F hF ⟨k,hk,hs⟩ hr hw n hn x
  have he := sub_pos.mpr hm
  have hb := normalized_bounds he hk hδ hH hK hF hs hr hw h₀ hD hstep n hn x
  rw [recover he F n,norm_smul,Real.norm_of_nonneg (denom_pos he n).le]
  refine (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_right (hgeom n hn) (exp_pos _).le)) (denom_pos he n).le).trans_eq ?_
  rw [denom,pow_succ,mul_pow]
  ring

/-- Qualitative input from the weighted translation orbit. -/
lemma qualitative {m : ℝ} (hm : 1 < m) {F : BVelocity} (hF : shock m F) :
    ∃ k > (0:ℝ), SmoothDecay k F := by
  obtain ⟨d,hd,h⟩ := spatial_regularity hm
  obtain ⟨hp,hc⟩ := Shock.Assembly.of_shock hm hF
  exact ⟨d*(m-1),mul_pos hd (sub_pos.mpr hm),h m ⟨hm,le_rfl⟩ F hp hc⟩

/-- Estimates for one fixed profile. The constants here can depend
on that profile and its Mach number. -/
theorem fixed_bounds {m : ℝ} (hm : 1 < m) {F : BVelocity} (hF : shock m F) :
    ContDiff ℝ ∞ F ∧ ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ δ > (0:ℝ), Bounds F m C A δ := by
  let b := sonic.liftMoments
  obtain ⟨k,hk,hs⟩ := qualitative hm hF
  obtain ⟨d,hd,K,hK,hr⟩ := fixed_recovery b sonic.lift_apply hm hF hs.1
  obtain ⟨δ,hδ,H,hH,hw⟩ := weighted_end b sonic.lift_apply hm
  obtain ⟨C,hC,A,hA,h⟩ := factorial_bounds b hd hK hH hδ
  exact ⟨hs.1,C,hC,A,hA,δ,hδ,h m hm F hF ⟨k,hk,hs⟩ hr (hw m ⟨hm,le_rfl⟩ F hF)⟩

end Shock.Fredholm.Gevrey
