import Shock.Fredholm.Collision
import Shock.Fredholm.HighInverse

/-! The derivative as an operator-valued continuous linear map. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma source_ext {f g : Velocity} (h : ∀ v, source f v = source g v) : f = g :=
  (ZeroAtInftyContinuousMap.ext fun v =>
    (div_left_inj' (load_pos v).ne').mp (h v))

lemma source_add (f g : Velocity) (v : V) : source (f+g) v = source f v + source g v :=
  add_div _ _ _
lemma source_sub (f g : Velocity) (v : V) : source (f-g) v = source f v - source g v :=
  sub_div _ _ _
lemma source_smul (c : ℝ) (f : Velocity) (v : V) : source (c • f) v = c * source f v :=
  mul_div_assoc _ _ _
lemma physical_add (f g : Velocity) (v : V) :
    physical (f+g) v = physical f v + physical g v := add_div _ _ _
lemma physical_smul (c : ℝ) (f : Velocity) (v : V) :
    physical (c • f) v = c * physical f v := mul_div_assoc _ _ _

lemma freq_add (f g : Velocity) (v : V) : frequency8 (physical (f+g)) v =
    frequency8 (physical f) v + frequency8 (physical g) v := by
  unfold frequency8
  simp_rw [physical_add,mul_add]
  exact integral_add (signed_integrable_frequency (physical_cont f).measurable (physical_bound f) v)
    (signed_integrable_frequency (physical_cont g).measurable (physical_bound g) v)

lemma freq_smul (c : ℝ) (f : Velocity) (v : V) : frequency8 (physical (c • f)) v =
    c * frequency8 (physical f) v := by
  unfold frequency8
  rw [← integral_const_mul]
  simp_rw [physical_smul,mul_left_comm c]

def mixed (f h : Velocity) : Velocity := collision (f+h) - collision f - collision h

theorem source_mixed (f h : Velocity) (v : V) : source (mixed f h) v = linearized f h v := by
  have he := expansion f h 1 v
  rw [one_smul] at he
  simp only [mixed,source_sub,source_collision]
  linarith only [he]

lemma mixed_symm (f h : Velocity) : mixed f h = mixed h f := by
  unfold mixed
  rw [add_comm f]
  abel

lemma mixed_add (f h k : Velocity) : mixed f (h+k) = mixed f h + mixed f k := by
  apply source_ext
  intro v
  have he (p : V × S) : linearGainTerm (physical f) (physical (h+k)) v p =
      linearGainTerm (physical f) (physical h) v p + linearGainTerm (physical f) (physical k) v p := by
    simp only [linearGainTerm,physical_add]
    ring
  have hi (q : Velocity) := integrable_linearGainTerm (physical_cont f).measurable
    (physical_cont q).measurable (physical_bound f) (physical_bound q) v
  simp only [source_add,source_mixed,linearized,linearPart,physical_add,freq_add]
  simp_rw [he,integral_add (hi h) (hi k)]
  ring

lemma mixed_smul (c : ℝ) (f h : Velocity) : mixed f (c • h) = c • mixed f h := by
  apply source_ext
  intro v
  have he (p : V × S) : linearGainTerm (physical f) (physical (c • h)) v p =
      c * linearGainTerm (physical f) (physical h) v p := by
    simp only [linearGainTerm,physical_smul]
    ring
  simp only [source_smul,source_mixed,linearized,linearPart,physical_smul,freq_smul]
  simp_rw [he,integral_const_mul]
  ring

def mixedLM : Velocity →ₗ[ℝ] Velocity →ₗ[ℝ] Velocity :=
  LinearMap.mk₂ ℝ mixed (by
    intro f h k
    rw [mixed_symm (f+h),mixed_add,mixed_symm k f,mixed_symm k h])
    (by intro c f h; rw [mixed_symm,mixed_smul,mixed_symm]) mixed_add mixed_smul

lemma unit_collision_bound {f : Velocity} {b : ℝ} (hf : ‖f‖ ≤ b) :
    ‖collision f‖ ≤ b * (collisionConstant * b) := by
  have hb := (norm_nonneg f).trans hf
  have := collisionConstant_nn
  exact (collision_bound f).trans (by gcongr)

lemma mixed_unit (f h : Velocity) (hf : ‖f‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    ‖mixed f h‖ ≤ 6 * collisionConstant := by
  have ha := unit_collision_bound (f := f+h) ((norm_add_le f h).trans (add_le_add hf hh))
  unfold mixed
  have hb := norm_sub_le (collision (f+h)) (collision f)
  have hc := norm_sub_le (collision (f+h) - collision f) (collision h)
  linarith only [ha,hb,hc,unit_collision_bound hf,unit_collision_bound hh]

lemma linear_unit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X →ₗ[ℝ] Y) (C : ℝ)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ C) (x : X) : ‖F x‖ ≤ C * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have hu := h (‖x‖⁻¹ • x) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne'])
  rwa [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_eq_div,
    div_le_iff₀ hn] at hu

lemma bilinear_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] X →ₗ[ℝ] X) (C : ℝ)
    (h : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x y‖ ≤ C) (x y : X) :
    ‖F x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  linear_unit (F x) _ (fun k hk => linear_unit (F.flip k) C (fun g hg => h g k hg hk) x) y

lemma mixedLM_apply (f h : Velocity) : mixedLM f h = mixed f h := rfl

lemma mixed_bound (f h : Velocity) : ‖mixedLM f h‖ ≤ 6 * collisionConstant * ‖f‖ * ‖h‖ := by
  apply bilinear_unit (X := Velocity) mixedLM (6 * collisionConstant) _ f h
  intro x y hx hy
  rw [mixedLM_apply]
  exact mixed_unit x y hx hy

def L : Velocity →L[ℝ] VelocityOp :=
  LinearMap.mkContinuous₂ (E := Velocity) (F := Velocity) (G := Velocity)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) mixedLM (6 * collisionConstant) mixed_bound

lemma L_apply (f h : Velocity) : L f h = mixedLM f h := rfl

theorem source_L (f h : Velocity) (v : V) : source (L f h) v =
    linearPart (physical f) (physical h) v - frequency8 (physical f) v * physical h v :=
  by rw [L_apply,mixedLM_apply,source_mixed]; rfl

lemma L_symm (f h : Velocity) : L f h = L h f := by
  simp only [L_apply,mixedLM_apply]
  exact mixed_symm f h

theorem L_diag (f : Velocity) : L f f = (2 : ℝ) • collision f := by
  apply source_ext
  intro v
  rw [source_L,source_smul,source_collision,velocityQ,linearPart,GainV]
  have he (p : V × S) : linearGainTerm (physical f) (physical f) v p =
      2 * gainTerm (physical f) v p := by
    simp only [linearGainTerm,gainTerm,childPair]
    ring
  simp_rw [he,integral_const_mul]
  ring

lemma quadratic_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X →L[ℝ] X) (q : X → X) (hs : ∀ x y, B x y = B y x)
    (hq : ∀ x, B x x = (2:ℝ) • q x) (x : X) : HasFDerivAt q (B x) x := by
  have hd := B.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) x) (hasFDerivAt_id (𝕜 := ℝ) x)
  have hd' := hd.const_smul (2:ℝ)⁻¹
  convert hd' using 1
  · funext z
    change q z = (2:ℝ)⁻¹ • B z z
    rw [hq,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  · apply ContinuousLinearMap.ext
    intro y
    change B x y = (2:ℝ)⁻¹ • (B x y + B y x)
    rw [hs y,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem collision_derivative (f : Velocity) : HasFDerivAt collision (L f) f :=
  quadratic_derivative (X := Velocity) L collision L_symm L_diag f

end Shock.Fredholm
