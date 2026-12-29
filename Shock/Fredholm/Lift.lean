import Shock.Fredholm.Maxwellian
import Shock.Fredholm.Correlation

/-! Moment right inverses and the flux constraint for entire solutions. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def pairing (p q : Moments) := p.1*q.1 + p.2.1*q.2.1 + p.2.2.1*q.2.2.1 +
    p.2.2.2.1*q.2.2.2.1 + p.2.2.2.2*q.2.2.2.2

lemma integral_pairing (p : Moments) (f : Velocity) :
    Integrable (fun v => polynomial p v * source f v) ∧
    (∫ v, polynomial p v * source f v) = pairing p (moments f) := by
  have hi := (test_integrable (φ := fun _ => 1) continuous_const
    (fun v => by simp [one_le_E]) f).const_mul p.1
  have hj := (test_integrable (φ := axial) (by unfold axial; fun_prop)
    (fun v => (abs_axial_le_norm v).trans (norm_le_E v)) f).const_mul p.2.1
  have hk := (test_integrable (φ := fun v => ‖v‖^2) (by fun_prop) (fun v => by
    rw [abs_of_nonneg (sq_nonneg _), E]; linarith) f).const_mul p.2.2.1
  have hl := (test_integrable (φ := fun v => v 0) (by fun_prop)
    (fun v => (coord_bound8 v 0).trans (norm_le_E v)) f).const_mul p.2.2.2.1
  have hm := (test_integrable (φ := fun v => v 1) (by fun_prop)
    (fun v => (coord_bound8 v 1).trans (norm_le_E v)) f).const_mul p.2.2.2.2
  have he (v : V) : polynomial p v * source f v =
      (p.1*(1*source f v) + p.2.1*(axial v * source f v)) + p.2.2.1*(‖v‖^2 * source f v) +
        p.2.2.2.1*(v 0 * source f v) + p.2.2.2.2*(v 1 * source f v) := by
    unfold polynomial
    ring
  simp_rw [he]
  refine ⟨(((hi.add hj).add hk).add hl).add hm,?_⟩
  refine (integral_add (((hi.add hj).add hk).add hl) hm).trans ?_
  rw [integral_add' ((hi.add hj).add hk) hl,integral_add' (hi.add hj) hk,integral_add' hi hj]
  rw [integral_const_mul p.1,integral_const_mul p.2.1,integral_const_mul p.2.2.1,
    integral_const_mul p.2.2.2.1,integral_const_mul p.2.2.2.2]
  rfl

abbrev LiftTo (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Moments →L[ℝ] Y
abbrev Lifting := LiftTo Velocity

namespace Gas
variable (m : Gas)

def tangentMap : Moments →ₗ[ℝ] Velocity where
  toFun := m.tangent
  map_add' p q := by
    apply physical_ext
    intro v
    rw [physical_add,tangent_apply,tangent_apply,tangent_apply]
    simp only [polynomial,Prod.fst_add,Prod.snd_add]
    ring
  map_smul' a p := by
    apply physical_ext
    intro v
    change physical _ v = physical (a • m.tangent p) v
    rw [physical_smul,tangent_apply,tangent_apply]
    simp only [polynomial,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

lemma moment_injective {p : Moments} (h : moments (m.tangent p) = 0) : p = 0 := by
  obtain ⟨hi,hj⟩ := integral_pairing p (m.tangent p)
  rw [h] at hj
  have h0 : pairing p 0 = 0 := by simp [pairing]
  have he (v : V) : polynomial p v * source (m.tangent p) v =
      speed v * m.μ v * polynomial p v ^ 2 := by rw [source_speed,tangent_apply]; ring
  have hn (v : V) : 0 ≤ polynomial p v * source (m.tangent p) v := by
    rw [he]
    exact mul_nonneg (mul_pos (speed_pos v) (m.positive v)).le (sq_nonneg _)
  apply polynomial_faithful
  intro v
  by_contra hx
  have hv : polynomial p v * source (m.tangent p) v ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mul_pos (speed_pos v) (m.positive v)).ne' (pow_ne_zero _ hx)
  exact (integral_pos_of_integrable_nonneg_nonzero
    ((polynomial_cont p).mul (source_cont _)) hi hn hv).ne (hj.trans h0).symm

def gram : Moments ≃ₗ[ℝ] Moments :=
  LinearEquiv.ofInjectiveEndo (moments.toLinearMap.comp m.tangentMap) (by
    intro x y h
    apply sub_eq_zero.mp
    apply m.moment_injective
    change (moments.toLinearMap.comp m.tangentMap) (x-y) = 0
    rw [map_sub,h,sub_self])

def liftMoments : Lifting :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Moments) (F' := Velocity) (m.tangentMap.comp m.gram.symm.toLinearMap)

theorem lift_apply (p : Moments) : moments (m.liftMoments p) = p :=
  m.gram.apply_symm_apply p

end Gas

def coefficient (b : Lifting) (f : Velocity) : VelocityOp := (show VelocityOp from b.comp flux) - L f

lemma coefficient_apply (b : Lifting) (f h : Velocity) :
    coefficient b f h = b (flux h) - L f h := rfl

lemma projected_coefficient (b : Lifting) (hb : ∀ p, moments (b p) = p) (f h : Velocity) :
    moments (coefficient b f h) = flux h := by
  rw [coefficient_apply,moments_sub,hb,moments_L,sub_zero]

lemma bounded_homogeneous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℝ →ᵇ Y) (h : ∀ x, HasDerivAt f (-(f x)) x) (x : ℝ) : f x = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp s • f s) 0 t := by
    simpa using! ((Real.hasDerivAt_exp t).smul (h t))
  have he (s : ℝ) : Real.exp s • f s = Real.exp x • f x :=
    constant_of_zero_derivative hd s x
  by_contra hn
  have hp : 0 < ‖Real.exp x • f x‖ := norm_pos_iff.mpr
    (smul_ne_zero (Real.exp_pos _).ne' hn)
  obtain ⟨s,hs⟩ := ((Real.tendsto_exp_atBot.const_mul ‖f‖).eventually
    (gt_mem_nhds (show ‖f‖ * 0 < ‖Real.exp x • f x‖ by rwa [mul_zero]))).exists
  rw [← he s,norm_smul,Real.norm_of_nonneg (Real.exp_pos s).le,mul_comm ‖f‖] at hs
  exact hs.not_ge (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (Real.exp_pos _).le)

abbrev BPath (Y : Type*) [NormedAddCommGroup Y] := ℝ →ᵇ Y
abbrev BVelocity := BPath Velocity

lemma clm_derivative {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : Y →L[ℝ] Z) {f : ℝ → Y} {v : Y} {x : ℝ}
    (hd : HasDerivAt f v x) : HasDerivAt (fun t => P (f t)) (P v) x :=
  P.hasFDerivAt.comp_hasDerivAt x hd

theorem flux_zero (b : Lifting) (hb : ∀ p, moments (b p) = p) (F : ℝ → Velocity)
    (h : BVelocity)
    (he : ∀ x, HasDerivAt (fun t => transport (h t)) (-coefficient b (F x) (h x)) x)
    (x : ℝ) : flux (h x) = 0 := by
  apply bounded_homogeneous (flux.compLeftContinuousBounded ℝ h) _ x
  intro t
  have hd := clm_derivative (Y := Velocity) (Z := Moments) moments (he t)
  have hn (g : Velocity) : moments (-g) = -moments g := map_neg moments g
  rw [hn,projected_coefficient b hb] at hd
  exact hd

theorem corrected_equation (b : Lifting) (hb : ∀ p, moments (b p) = p)
    (f : Velocity) (h : BVelocity) :
    Entire (Y := Velocity) (Z := Velocity) transport (coefficient b f) h ↔
    (∀ x, flux (h x) = 0) ∧
    ∀ x, HasDerivAt (fun t => transport (h t)) (L f (h x)) x := by
  have he (hz : ∀ x, flux (h x) = 0) (x : ℝ) :
      -coefficient b f (h x) = L f (h x) := by
    have h0 : b 0 = 0 := map_zero b
    rw [coefficient_apply,hz,h0]
    exact (neg_sub (0:Velocity) (L f (h x))).trans (sub_zero (L f (h x)))
  constructor
  · intro hE
    have hz := flux_zero b hb (fun _ => f) h hE
    exact ⟨hz,fun x => he hz x ▸ hE x⟩
  · rintro ⟨hz,hd⟩ x
    rw [he hz]
    exact hd x

end Shock.Fredholm
