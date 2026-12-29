import Shock.Fredholm.ScalarBound
import Shock.Fredholm.Velocity

/-! Scalar inversion with one initial value, in the decaying path space. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm

abbrev ScalarPath := Decay ℝ

variable {k : ℝ} {f y : ScalarPath}

theorem ScalarODE.sup (h : ScalarODE k f y) (hk : 0 < k) :
    ‖y‖ ≤ |y 0| + 4 * ‖f‖ / k :=
  sup_le (by positivity) fun x => by
    rw [Real.norm_eq_abs]
    exact h.bound hk f.continuous (norm_nonneg f) (point_le f) x

theorem ScalarODE.derivative (h : ScalarODE k f y) (hk : 0 < k) :
    ∃ z : ScalarPath, (∀ x, HasDerivAt y (z x) x) ∧ ‖z‖ ≤ k*‖y‖ + ‖f‖ := by
  have hb (x : ℝ) : ‖slowDrift k x * y x‖ ≤ k * ‖y x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (slowDrift_bound hk x) (norm_nonneg _)
  have ht : Tendsto (fun x => slowDrift k x * y x) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero_norm hb (by simpa using (zero_at_infty y).norm.const_mul k)
  let z : ScalarPath :=
    ⟨⟨_,(slowDrift_cont k).mul y.continuous⟩,ht⟩
  refine ⟨z + f,h,(norm_add_le _ _).trans (add_le_add_left ?_ _)⟩
  exact sup_le (by positivity) fun x => (hb x).trans (mul_le_mul_of_nonneg_left (point_le y x) hk.le)

theorem scalar_inverse (hk : 0 < k) (f : ScalarPath) (c : ℝ) :
    ∃! y : ScalarPath, ScalarODE k f y ∧ y 0 = c := by
  let u (x : ℝ) := c + ∫ t in (0:ℝ)..x, factor k t * f t
  let v (x : ℝ) := u x / factor k x
  have hi : Continuous (fun t => factor k t * f t) := (factor_cont k).mul f.continuous
  have hu (x : ℝ) : HasDerivAt u (factor k x * f x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 x)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).const_add c
  have hv : ScalarODE k f v := by
    intro x
    convert (hu x).fun_div (factor_deriv k x) (factor_pos _ _).ne' using 1
    unfold v
    have := factor_pos k x
    field_simp
    ring
  have hv0 : v 0 = c := by simp [v,u,factor_zero]
  refine ⟨⟨⟨v,continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt⟩,
    hv.decay hk f.continuous (zero_at_infty f)⟩,⟨hv,hv0⟩,?_⟩
  rintro z ⟨hz,hz0⟩
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change z x = v x
  apply mul_left_cancel₀ (factor_pos k x).ne'
  have he := (hz.integrate f.continuous 0 x).trans (hv.integrate f.continuous 0 x).symm
  rw [hz0,hv0] at he
  linarith only [he]

end Shock.Fredholm
