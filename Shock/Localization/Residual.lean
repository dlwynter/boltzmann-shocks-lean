import Shock.Localization.EndControl
import Shock.Localization.Entrance
import Shock.Localization.Window

/-! The frozen line operator on a weighted difference from an end state.
The flux correction vanishes identically. The remaining source is quadratic
in the difference, together with the derivative of the weight. -/

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem weightedResidual (a : Y →L[ℝ] Y) (ha : ∀ y, ‖a y‖ ≤ ‖y‖)
    (B : Y →L[ℝ] Y) {k s L : ℝ} (hk : 0 < k) (X : ℝ) (F G : BPath Y) (l r f : Y)
    (hl : Tendsto F atBot (𝓝 l)) (hr : Tendsto F atTop (𝓝 r))
    (hs : (s = -1 ∧ f = l) ∨ (s = 1 ∧ f = r))
    (hg : Tendsto G atBot (𝓝 0)) (hj : Tendsto G atTop (𝓝 0))
    (hd : ∀ x, HasDerivAt (fun t => a (F t)) (G x) x)
    (hq : ∀ x, ‖G x + B (F x - f)‖ ≤ L * ‖F x - f‖ * ‖F x - f‖) :
    ∃ z : Domain a,
      (∀ x, ‖val a z x‖ = window k s X x * ‖F x - f‖) ∧
      ∀ x, ‖line a (frozen B) z x‖ ≤ (L * ‖F x - f‖ + k) * ‖val a z x‖ := by
  let H := F - constantL f
  have hH (x) : H x = F x - f := rfl
  have ht (x) : HasDerivAt (fun t => a (H t)) (G x) x := by
    simp only [hH,map_sub a]
    exact (hd x).sub_const (a f)
  have he : (s = -1 ∧ l-f = 0) ∨ (s = 1 ∧ r-f = 0) := by
    rcases hs with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact Or.inl ⟨h,sub_self _⟩
    exact Or.inr ⟨h,sub_self _⟩
  have hs' : |s| = 1 := by rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  obtain ⟨z,hz,hg'⟩ := windowGraph a hk X H G (hl.sub_const f) (hr.sub_const f) he hg hj ht
  have hn (x) : ‖val a z x‖ = window k s X x * ‖F x - f‖ := by
    rw [hz,hH,norm_smul,Real.norm_of_nonneg (window_pos _ _ _ _).le]
  refine ⟨z,hn,fun x => ?_⟩
  have hy : line a (frozen B) z x = window k s X x • (G x + B (F x - f)) +
      driftWeight k s X x • a (val a z x) := by
    change grad a z x + B (val a z x) = _
    rw [hg',hz,hH,map_smul B,smul_add]
    abel
  rw [hy,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (window_pos _ _ _ _).le]
  refine add_le_add ?_ (mul_le_mul (drift_bound hk hs' X x) (ha _) (norm_nonneg _) hk.le)
  rw [hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hq x) (window_pos _ _ _ _).le

end

lemma frozen_remainder (b : Lifting) (u f : Velocity) (hf : flux u = flux f)
    (he : collision f = 0) :
    collision u + coefficient b f (u-f) = collision (u-f) := by
  have he' : f + (u-f) = u := by abel
  rw [coefficient_apply,map_sub flux,hf,sub_self,map_zero,L_expand,he',he]
  abel

lemma collision_end {l : Filter ℝ} {F : BVelocity} (g : Gas) (h : Tendsto F l (𝓝 g.M)) :
    Tendsto (boundedQ F) l (𝓝 0) := by
  have he := ((collision_derivative g.M).continuousAt.tendsto).comp h
  rw [g.equilibrium] at he
  exact he

lemma Facing.data {m s : ℝ} {f : Velocity} (h : Facing m s f) (hm : 1 < m) :
    flux (upstream m).M = flux f ∧ collision f = 0 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨rfl,(upstream m).equilibrium⟩
  rw [rightGas_eq hm.le]
  exact ⟨end_flux_eq m hm,(downstream m hm.le).equilibrium⟩

def quadCost : ℝ := collisionConstant + 1
theorem quadCost_pos : 0 < quadCost := add_pos_of_nonneg_of_pos collisionConstant_nn one_pos

-- Specialize the graph construction to the physical transport multiplier.
set_option linter.defProp false in
private def weightedKinetic (B : VelocityOp) {k s L : ℝ} (hk : 0 < k) (X : ℝ) :=
  weightedResidual (Y := Velocity) transport transport_norm B (s := s) (L := L) hk X

theorem shockResidual (b : Lifting) {m s k : ℝ} (hm : 1 < m) {F : BVelocity}
    (hF : shock m F) {f : Velocity} (hf : Facing m s f) (hk : 0 < k) (X : ℝ) :
    ∃ z : KineticDomain,
      (∀ x, ‖position z x‖ = window k s X x * ‖F x - f‖) ∧
      ∀ x, ‖endLine b f z x‖ ≤ (quadCost * ‖F x - f‖ + k) * ‖position z x‖ := by
  obtain ⟨hl,hr,ht,_⟩ := hF.1
  refine weightedKinetic (coefficient b f) (s := s) (L := quadCost) hk X F (boundedQ F)
    (upstream m).M (rightGas m).M f hl hr hf
    (collision_end (upstream m) hl) (collision_end (rightGas m) hr) ht ?_
  intro x
  obtain ⟨hflux,he⟩ := hf.data hm
  change ‖collision (F x) + coefficient b f (F x - f)‖ ≤ _
  rw [frozen_remainder b _ _ ((stationary_flux ht hl x).trans hflux) he]
  apply (collision_bound _).trans
  have h := norm_nonneg (F x - f)
  unfold quadCost
  nlinarith only [sq_nonneg ‖F x - f‖]

end Shock.Fredholm.Localization
