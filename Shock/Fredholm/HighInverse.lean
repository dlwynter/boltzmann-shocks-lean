import Shock.Fredholm.StrictTail
import Shock.Fredholm.Inverse

/-! Pointwise high-output damping implies a full-line inverse.
The operator may vary in space and may include velocity corrections. -/
noncomputable section
open Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm
open HardSpheres (V E W W_pos frequency8 linearPart velocityMass)
set_option backward.isDefEq.respectTransparency false

abbrev Field (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  ℝ →ᵇ (Y →L[ℝ] Y)
abbrev KineticField := Field Velocity
abbrev kinetic (A : KineticField) := line (Y := Velocity) (Z := Velocity) transport A

lemma damping_estimate {c M ν y z H : ℝ} (_hc : 0 < c) (hl : c ≤ ν) (hu : ν ≤ M)
    (hy : |y| ≤ H) (hz : |ν*y-z| ≤ 63/64*ν*H) :
    |M*y-z| ≤ (M-c/64)*H := by
  rw [show M*y-z = (M-ν)*y+(ν*y-z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [hz,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hl ((abs_nonneg _).trans hy)]

theorem damped_inverse (A : KineticField) (ν : ℝ → V → ℝ)
    {c M : ℝ} (hc : 0 < c) (hl : ∀ x v, c ≤ ν x v) (hu : ∀ x v, ν x v ≤ M)
    (hk : ∀ x v f, |ν x v * coord v f - coord v (A x f)| ≤ 63/64 * ν x v * ‖f‖) :
    (kinetic A).IsInvertible := by
  have hm := (hl 0 0).trans (hu 0 0)
  have hq : 0 ≤ M - c/64 := by linarith
  apply transport_inverse (mult (Y := Velocity) (Z := Velocity) A)
    (hc.trans_le hm) hq (by linarith)
  intro h
  refine sup_le (mul_nonneg hq (norm_nonneg h)) fun t =>
    coord_norm_le (mul_nonneg hq (norm_nonneg h)) fun v => ?_
  change |M * coord v (h t) - coord v (A t (h t))| ≤ _
  exact (damping_estimate hc (hl t v) (hu t v) (coord_le (h t) v) (hk t v _)).trans
    (mul_le_mul_of_nonneg_left (point_le h t) hq)

theorem compact_frequency_cap {K : Set Velocity} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ f ∈ K, ∀ v, frequency8 (physical f) v ≤ M * speed v := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun f => f) continuousOn_id
  refine ⟨2 * B * velocityMass,fun f hf v => ?_⟩
  have h : 1 + ‖v‖ ≤ 2 * speed v := by linarith [one_le_speed v,norm_le_speed v]
  refine ((le_abs_self _).trans (frequency_upper f v)).trans ?_
  have he := mul_le_mul h (hB f hf) (norm_nonneg f) (by have := speed_pos v; positivity)
  linarith only [mul_le_mul_of_nonneg_right he HardSpheres.velocityMass_nonneg]

lemma unit_ball_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : X → ℝ) (C : ℝ) (hs : ∀ c : ℝ, ∀ h, p (c • h) = c * p h)
    (hu : ∀ h, ‖h‖ ≤ 1 → ‖p h‖ ≤ C) : ∀ h, |p h| ≤ C * ‖h‖ := by
  intro h
  by_cases hh : h = 0
  · have hz := hs 0 (0 : X)
    simp only [zero_smul,zero_mul] at hz
    simp [hh,hz]
  have hn := norm_pos_iff.mpr hh
  have hb := hu (‖h‖⁻¹ • h) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne'])
  rwa [hs,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hn),inv_mul_eq_div,
    div_le_iff₀ hn] at hb

/-- Corrected high-velocity operators in the physical normalization.
A is specified by an evaluation identity, with no inverse hypothesis.
H contains the images of the correction on the velocity unit ball. -/
theorem high_inverse {K H : Set Velocity} (hK : IsCompact K)
    (ha : ∀ f ∈ K, Active f) (hH : IsCompact H) :
    ∃ R > 0, ∀ (F : ℝ → Velocity) (_ : ∀ x, F x ∈ K)
      (D : ℝ → VelocityOp) (_ : ∀ x h, ‖h‖ ≤ 1 → D x h ∈ H)
      (θ : V → ℝ) (_ : ∀ v, |θ v| ≤ 1) (_ : ∀ v, E v < R → θ v = 0)
      (A : KineticField), (∀ x h v, source (A x h) v =
        frequency8 (physical (F x)) v * physical h v -
          θ v * (linearPart (physical (F x)) (physical h) v + source (D x h) v)) →
        (kinetic A).IsInvertible := by
  obtain ⟨R,hr,hR⟩ := corrected_contraction hK ha hH
  obtain ⟨c,hc,hc'⟩ := frequency_floor hK ha
  obtain ⟨M,hm⟩ := compact_frequency_cap hK
  refine ⟨R,hr,?_⟩
  intro F hF D hD θ hθ hθ0 A he
  let ν := fun x v => frequency8 (physical (F x)) v / speed v
  have hl (x v) : c ≤ ν x v := (le_div_iff₀ (speed_pos v)).mpr (hc' _ (hF x) v)
  apply damped_inverse A ν hc hl (M := M)
    (fun x v => (div_le_iff₀ (speed_pos v)).mpr (hm _ (hF x) v))
  intro x v
  let P (h : Velocity) := ν x v * coord v h - coord v (A x h)
  have hu (h : Velocity) (hh : ‖h‖ ≤ 1) : ‖P h‖ ≤ 63/64 * ν x v := by
    let k := linearPart (physical (F x)) (physical h) v + source (D x h) v
    have hw := W_pos v
    have hs := speed_pos v
    have hid : P h = θ v * (W v * k / speed v) := by
      have h₁ := he x h v
      change (A x h).val v / (W v / speed v) =
        frequency8 (physical (F x)) v * (h.val v / W v) - θ v * k at h₁
      rw [div_eq_iff (div_pos hw hs).ne'] at h₁
      change frequency8 (physical (F x)) v / speed v * h.val v - (A x h).val v = _
      rw [h₁]
      field_simp
      ring
    rw [hid,Real.norm_eq_abs,abs_mul,abs_div,abs_mul,abs_of_pos hw,abs_of_pos hs]
    rcases lt_or_ge (E v) R with ht|ht
    · rw [hθ0 v ht,abs_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hc.le.trans (hl x v))
    · apply (mul_le_of_le_one_left (by positivity) (hθ v)).trans
      unfold ν
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hR v ht _ (hF x) h hh _ (hD x h hh)) hs.le
  exact unit_ball_bound (X := Velocity) P _ (fun c h => by
    unfold P
    have h₁ : coord v (c • h) = c * coord v h := map_smul (coord v) c h
    have h₂ : coord v (A x (c • h)) = c * coord v (A x h) :=
      (congrArg (coord v) (map_smul (A x) c h)).trans (map_smul (coord v) c _)
    rw [h₁,h₂]
    ring) hu

end Shock.Fredholm
