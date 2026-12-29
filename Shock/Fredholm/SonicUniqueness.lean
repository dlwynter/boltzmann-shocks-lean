import Shock.Fredholm.Slab
import Shock.Fredholm.WeightedSonic

/-! The small-coefficient lemma on bounded paths and uniqueness in a fixed,
Mach-independent neighborhood. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma rescale_equation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : Endomorphism X) (f g x y : X) (s k : ℝ)
    (hx : x = s • f) (hy : y = s • g + k • A x) :
    y + B x - k • A x = s • (g + B f) := by
  rw [hy,hx,map_smul B,smul_add]
  abel

theorem small_coefficient (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ δ > 0, ∀ F G : BVelocity, (∀ x, HasDerivAt (fun t => transport (F t)) (G x) x) →
      density (F 0) = 0 → (∀ x, ‖G x + coefficient b sonic.M (F x)‖ ≤ δ*‖F x‖) → F = 0 := by
  obtain ⟨k,hk,C,hc,hi⟩ := weighted_coercive b hb
  obtain ⟨δ,hd,hs⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ,hd,fun F G he hp hsmall => ?_⟩
  obtain ⟨h,hf,hg⟩ := localization (X := Velocity) hk transport F G he
  change ∀ x, position h x = _ at hf
  change ∀ x, derivative h x = _ at hg
  have hph : phaseOnGraph h = 0 := by
    change density (position h 0) = 0
    rw [hf,map_smul density,hp,smul_zero]
  have hl : ‖adjusted b (weightedTransport k) h‖ ≤ δ*‖position h‖ := by
    refine sup_le (Y := Velocity) (by positivity) fun x => ?_
    have hx : adjusted b (weightedTransport k) h x =
        omega k x • (G x + coefficient b sonic.M (F x)) :=
      rescale_equation (X := Velocity) transport (coefficient b sonic.M) (F x) (G x)
        (position h x) (derivative h x) _ _ (hf x) (hg x)
    rw [hx,norm_smul]
    refine (mul_le_mul_of_nonneg_left (hsmall x) (norm_nonneg _)).trans ?_
    rw [mul_left_comm,← norm_smul,← hf x]
    exact mul_le_mul_of_nonneg_left (point_le _ _) hd.le
  have hu := (hi h hph).trans (mul_le_mul_of_nonneg_left hl hc.le)
  rw [← mul_assoc] at hu
  have hz : position h = 0 := by
    by_contra hn
    exact hu.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hs)
  apply BoundedContinuousFunction.ext
  intro x
  have hx := hf x
  rw [hz,ZeroAtInftyContinuousMap.zero_apply] at hx
  exact (smul_eq_zero.mp hx.symm).resolve_left (omega_pos k x).ne'

lemma perturb_difference {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] Endomorphism X) (Q : X → X)
    (hs : ∀ x y, L x y = L y x) (hd : ∀ x, L x x = (2:ℝ) • Q x) (u v w : X) :
    Q u - Q v + (0 - L w (u-v)) = L ((1/2:ℝ) • ((u-w)+(v-w))) (u-v) := by
  have he : Q u - Q v = L ((1/2:ℝ) • (u+v)) (u-v) := by
    rw [diagonal_half L Q hd u,diagonal_half L Q hd v]
    exact halfSquare_sub L hs _ _
  rw [he,show (1/2:ℝ) • ((u-w)+(v-w)) = (1/2:ℝ) • (u+v) - w by module,
    map_sub L,sub_apply,zero_sub,← sub_eq_add_neg]

lemma difference_bound (b : Lifting) {u v : Velocity} (hf : flux u = flux v)
    {r : ℝ} (hu : ‖u - sonic.M‖ ≤ r) (hv : ‖v - sonic.M‖ ≤ r) :
    ‖collision u - collision v + coefficient b sonic.M (u-v)‖ ≤
      6 * collisionConstant * r * ‖u-v‖ := by
  rw [coefficient_apply,map_sub flux,hf,sub_self,map_zero,
    perturb_difference (X := Velocity) L collision L_symm L_diag]
  have hh : ‖(1/2:ℝ) • ((u-sonic.M)+(v-sonic.M))‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hu,hv,norm_add_le (u-sonic.M) (v-sonic.M)]
  have := collisionConstant_nn
  refine (mixed_bound _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (norm_nonneg (u-v))

lemma sub_transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Endomorphism X)
    {F G : ℝ → X} {x : ℝ} {u v : X}
    (hf : HasDerivAt (fun t => A (F t)) u x) (hg : HasDerivAt (fun t => A (G t)) v x) :
    HasDerivAt (fun t => A (F t - G t)) (u-v) x := by
  simp only [map_sub A]
  exact hf.sub hg

theorem fixed_neighborhood_unique :
    ∃ r > 0, ∀ (m : ℝ) (F G : BVelocity), signedShock m F → signedShock m G →
      ‖F - fixed sonic.M‖ ≤ r → ‖G - fixed sonic.M‖ ≤ r → F = G := by
  obtain ⟨δ,hd,he⟩ := small_coefficient sonic.liftMoments sonic.lift_apply
  obtain ⟨r,hr,hs⟩ := exists_pos_mul_lt hd (6*collisionConstant)
  refine ⟨r,hr,fun m F G hf hg hu hv => ?_⟩
  apply sub_eq_zero.mp
  apply he _ (boundedQ F - boundedQ G)
  · intro x
    have h := sub_transport (X := Velocity) transport (F := F) (G := G) (hf.2.2.1 x) (hg.2.2.1 x)
    exact h
  · change density (F 0 - G 0) = 0
    rw [map_sub density,show density (F 0) = density (G 0) from hf.2.2.2.trans hg.2.2.2.symm,sub_self]
  · intro x
    have hflux := (stationary_flux hf.2.2.1 hf.1 x).trans (stationary_flux hg.2.2.1 hg.1 x).symm
    exact (difference_bound sonic.liftMoments hflux
      (((F-fixed sonic.M).norm_coe_le_norm x).trans hu)
      (((G-fixed sonic.M).norm_coe_le_norm x).trans hv)).trans
      (mul_le_mul_of_nonneg_right hs.le (norm_nonneg (F x-G x)))

end Shock.Fredholm
