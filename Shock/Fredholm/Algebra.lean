import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Small algebraic targets for "The Fredholm index of hard-sphere shocks".
Candidate source for the pinned hard-sphere project. Check it with Lean before
importing. All facts here concern scalar identities, not the kinetic estimates.
-/

noncomputable section
namespace Shock.Fredholm

/-- Expansion of the determinant along the first row of the Maxwellian
flux Jacobian in mass density, bulk velocity and temperature coordinates. -/
theorem flux_det (ρ u T : ℝ) :
    u * (2*ρ*u * (5*ρ*u) - ρ * (ρ * (3*u^2 + 5*T))) -
      ρ * ((u^2 + T) * (5*ρ*u) - ρ * (u * (u^2 + 5*T))) =
      ρ^2 * u * (3*u^2 - 5*T) := by
  ring

/-- Normal momentum and energy components of Jr = (u-c) Πr. The mass
component is u-c. The density derivative in the acoustic vector is one. -/
theorem acoustic_flux (u c T : ℝ) (hc : 3*c^2 = 5*T) :
    (u^2 + T - 2*u*c + 2*T/3 = (u-c)*(u-c)) ∧
    (u * (u^2 + 5*T) - (3*u^2 + 5*T)*c + 10*u*T/3 =
       (u-c) * (u^2 - 2*c*u + 5*T)) := by
  constructor
  · linear_combination -(1/3) * hc
  · linear_combination -(2*u/3) * hc

/-- The left null vector kills the three flux columns at (1,c,1). -/
theorem sonic_left_null (c : ℝ) (hc : 3*c^2 = 5) :
    (4*c^2/3 * c - 5*c/3 * (c^2+1) + (1/3)*c*(c^2+5) = 0) ∧
    (4*c^2/3 - 5*c/3 * (2*c) + (1/3)*(3*c^2+5) = 0) ∧
    (-(5*c/3) + (1/3)*(5*c) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · linear_combination -(1/3) * hc
  · ring

/-- z₀ · Πr at the sonic state. -/
theorem sonic_pairing (c : ℝ) (hc : 3*c^2 = 5) :
    4*c^2/3 + (1/3) * (c^2 - 2*c*c + 5) = 10/3 := by
  linear_combination (1/3) * hc

def downstreamDensity (m : ℝ) := 4*m^2/(m^2+3)
def downstreamSpeed (c m : ℝ) := c*(m^2+3)/(4*m)
def downstreamTemp (m : ℝ) := (5*m^2-1)*(m^2+3)/(16*m^2)

/-- The third equality is the specific energy per unit mass flux.
The fourth equality encodes the downstream Mach number without a square root. -/
theorem end_flux (c m : ℝ) (hc : c^2 = 5/3) (hm : 1 < m) :
    downstreamDensity m * downstreamSpeed c m = c*m ∧
    downstreamDensity m * ((downstreamSpeed c m)^2 + downstreamTemp m) =
      (c*m)^2 + 1 ∧
    (downstreamSpeed c m)^2 + 5 * downstreamTemp m = (c*m)^2 + 5 ∧
    3*(downstreamSpeed c m)^2 * (5*m^2-1) =
      5 * downstreamTemp m * (m^2+3) := by
  have hm0 : 0 < m := by linarith
  have h1 : m ≠ 0 := ne_of_gt hm0
  have h2 : m^2 + 3 ≠ 0 := by positivity
  unfold downstreamDensity downstreamSpeed downstreamTemp
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp <;> ring
  · simp only [div_pow, mul_pow, hc]
    field_simp <;> ring
  · simp only [div_pow, mul_pow, hc]
    field_simp <;> ring
  · simp only [div_pow, mul_pow, hc]
    field_simp <;> ring

/-- Exact directional coupling to Δ/τ for the interpolating state.
Here q is λ applied to the quadratic collision term of Δ. -/
theorem chord_coefficient (s κ τ q : ℝ) (ht : τ ≠ 0) (hk : κ * τ = -q) :
    ((1-s)*(-q) + s*q) / τ = κ * (1-2*s) := by
  apply (div_eq_iff ht).2
  linear_combination (2*s-1) * hk

/-- Scalar component of the interpolated residual vanishes for every s. -/
theorem projected_residual (s κ τ q : ℝ) (hk : κ * τ = -q) :
    (κ*s*(1-s)) * τ - (s*(-q) + s^2*q) = 0 := by
  linear_combination s*(1-s) * hk

end Shock.Fredholm
end
