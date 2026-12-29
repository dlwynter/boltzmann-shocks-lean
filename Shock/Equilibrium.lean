import Shock.DetailedBalance
import Shock.MaxwellFlux
import Shock.ShiftFlux

/-! Classification of the non-vacuum equality case. The normal velocity and
temperature are obtained by completing the square in the logarithm. -/
noncomputable section
open MeasureTheory HardSpheres
open scoped RealInnerProductSpace
namespace Shock
variable {g : Y}

theorem equilibrium_shape (hn : ∀ v, 0 ≤ phys g v) (hρ : 0 < density g)
    (hb : DetailedBalance (phys g)) :
    ∃ (A : ℝ) (d : V) (k : ℝ), 0 < A ∧ 0 < k ∧ ∀ v, phys g v = A * Real.exp (-k * ‖v - d‖^2) := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < phys g z := by
    by_contra! h
    have hv : phys g = fun _ => 0 := funext fun v => le_antisymm (h v) (hn v)
    simp [density,hv] at hρ
  have hp := hb.positive (phys_continuous g) hn hz
  obtain ⟨a,b,c,hc,h⟩ := hb.log_form hp
  let d := (-1/(2*c)) • b
  have hd (v : V) : -2*c*⟪v,d⟫ = ⟪b,v⟫ := by
    rw [real_inner_comm]
    unfold d
    rw [real_inner_smul_left]
    have := hc.ne
    field_simp
  refine ⟨Real.exp (a - c*‖d‖^2),d,-c,Real.exp_pos _,neg_pos.mpr hc,fun v => ?_⟩
  rw [← Real.exp_log (hp v),← Real.exp_add,h,norm_sub_sq_real,neg_neg]
  congr 1
  linarith only [hd v]

theorem phys_ext {f g : Y} (h : ∀ v, phys f v = phys g v) : f = g := by
  apply ZeroAtInftyContinuousMap.ext
  intro v
  change f.val v = g.val v
  rw [← weighted_phys,← weighted_phys,h]

theorem Fluxes.centered_maxwell {m : ℝ} {ρ u T : ℝ} {hT : 0 < T}
    {s : V} (hs : axial s = 0)
    (h : Fluxes m (velocityShift s (maxwell ρ u T hT))) : s = 0 := by
  have hm := h.1
  rw [mass_flux_velocityShift hs] at hm
  have ht (i : Fin 3) (hi : i ≠ Fin.last 2) : s i = 0 := by
    have hp := h.2.1 i
    rw [coord_flux_velocityShift hs,maxwell_momentum_flux,hm] at hp
    have hz (x : ℝ) : axis x i = 0 := by change i ≠ 2 at hi; simp [axis,hi]
    rw [hz,hz,zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_right (zero_lt_one.trans_le (speed_lower m)).ne'
  ext i
  by_cases hi : i = Fin.last 2
  · subst i
    exact hs
  exact ht i hi

theorem equilibrium_parameters {m : ℝ} (hf : Fluxes m g)
    (hn : ∀ v, 0 ≤ phys g v) (hρ : 0 < density g)
    (hb : DetailedBalance (phys g)) :
    ∃ (ρ u T : ℝ) (hT : 0 < T), g = maxwell ρ u T hT := by
  obtain ⟨A,d,k,_,hk,he⟩ := equilibrium_shape hn hρ hb
  let T := 1/(2*k)
  have ht : 0 < T := by unfold T; positivity
  let ρ := A * (2*Real.pi*T)^((3:ℝ)/2)
  let u := axial d
  let s := d - axis u
  have hs : axial s = 0 := by
    change axial d - axial (axis u) = 0
    rw [axial_axis]
    exact sub_self _
  have hh : g = velocityShift s (maxwell ρ u T ht) := by
    apply phys_ext
    intro v
    rw [he,phys_velocityShift,maxwell,phys_gaussian,amplitude]
    unfold ρ
    rw [mul_div_cancel_right₀ _ (by positivity),show 1/(2*T) = k by unfold T; field_simp,
      show v - s - axis u = v - d by unfold s; abel]
  rw [hh] at hf
  have hz := hf.centered_maxwell hs
  refine ⟨ρ,u,T,ht,phys_ext fun v => ?_⟩
  rw [hh,hz,phys_velocityShift,sub_zero]

end Shock
