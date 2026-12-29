import Shock.Equilibrium
import Shock.EndChecks

noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

theorem root_parameters {m ρ u T : ℝ} (hj : ρ*u = speed m)
    (hp : ρ*(u^2+T) = speed m ^ 2 + 1) (hk : ρ*u*(u^2+5*T) = speed m*(speed m^2+5)) :
    (ρ = 1 ∧ u = speed m ∧ T = 1) ∨
    (ρ = compression m ∧ u = speed m / compression m ∧ T = temperature m) := by
  have hs := zero_lt_one.trans_le (speed_lower m)
  have hu : u ≠ 0 := right_ne_zero_of_mul (hj.trans_ne hs.ne')
  rw [hj] at hk
  have ht := mul_left_cancel₀ hs.ne' hk
  have he : (u-speed m) * (4*speed m*u-(speed m^2+5)) = 0 := by
    linear_combination 5*u*hp - 5*(u^2+T)*hj - speed m * ht
  rcases mul_eq_zero.mp he with h|h
  · left
    have hu' := sub_eq_zero.mp h
    subst u
    exact ⟨mul_right_cancel₀ hu (hj.trans (one_mul _).symm),rfl,by linarith⟩
  right
  have hc := compression_pos m
  have h₁ : compression m * u = speed m := by
    apply mul_left_cancel₀ (show 4*speed m ≠ 0 by positivity)
    linear_combination compression m * h + compression_speed m
  have h₂ : u = speed m / compression m := (eq_div_iff hc.ne').mpr ((mul_comm _ _).trans h₁)
  refine ⟨mul_right_cancel₀ hu (hj.trans h₁.symm),h₂,?_⟩
  rw [h₂] at ht
  linarith [temperature_speed m]

theorem Fluxes.equilibrium {g : Y} {m : ℝ} (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v)
    (hb : DetailedBalance (phys g)) : g = left m ∨ g = right m := by
  obtain ⟨ρ,u,T,hT,rfl⟩ := equilibrium_parameters h hn
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 5/8) (h.density_floor hn)) hb
  have hj := h.1
  have hp := h.2.1 (Fin.last 2)
  have hk := h.2.2
  rw [maxwell_mass_flux] at hj
  rw [maxwell_energy_flux] at hk
  rw [maxwell_momentum_flux] at hp
  change axial (axis _) = axial (axis _) at hp
  rw [axial_axis,axial_axis] at hp
  rcases root_parameters hj hp hk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end Shock
