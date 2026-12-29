import Shock.Fredholm.Projection

/-! Exact acoustic eigenvector identities in the physical moment coordinates. -/
noncomputable section
open HardSpheres MeasureTheory
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma momentsY_apply (f : Velocity) :
    momentsY f = (∫ v, physical f v,∫ v, axial v * physical f v,∫ v, ‖v‖^2 * physical f v,
      ∫ v : V, v 0 * physical f v,∫ v : V, v 1 * physical f v) := by
  change (∫ v, 1 * source (embedding.op f) v,∫ v, axial v * source (embedding.op f) v,
    ∫ v, ‖v‖^2 * source (embedding.op f) v,
    ∫ v : V, v 0 * source (embedding.op f) v,∫ v : V, v 1 * source (embedding.op f) v) = _
  simp only [source_embedding,one_mul]

namespace Gas
variable (m : Gas)

theorem mode_moments (p : Moments) :
    momentsY (m.mode p) =
      m.toLab (p.1 + 3*m.T*p.2.2.1,m.T*p.2.1,3*m.T*p.1 + 15*m.T^2*p.2.2.1,
        m.T*p.2.2.2.1,m.T*p.2.2.2.2) := by
  have h (φ : V → ℝ) (a : ℝ) (ha : m.Average (fun v => φ (v+m.center)*polynomial p v) a) :
      (∫ v, φ v * physical (m.mode p) v) = a * m.mass := by
    rw [← integral_add_right_eq_self (fun v => φ v * physical (m.mode p) v) m.center]
    simp_rw [mode_shift,← mul_assoc]
    exact ha.eq
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rw [density_momentsY,mode_density]
    rfl
  · rw [momentsY_apply]
    apply h axial
    apply (((m.average_polynomial p).scale m.u).add (m.average_axial p)).congr _ rfl
    intro v
    rw [axial_add_center]
    ring
  · rw [momentsY_apply]
    apply h (fun v => ‖v‖^2)
    apply ((((m.average_polynomial p).scale (m.u^2)).add
      ((m.average_axial p).scale (2*m.u))).add (m.average_radial p)).congr _ rfl
    intro v
    rw [norm_add_center]
    ring
  · rw [momentsY_apply]
    apply h (fun v => v 0)
    exact (m.average_transverse0 p).congr
      (fun v => by rw [m.transverse_add_center v 0 (by decide)]) rfl
  · rw [momentsY_apply]
    apply h (fun v => v 1)
    exact (m.average_transverse1 p).congr
      (fun v => by rw [m.transverse_add_center v 1 (by decide)]) rfl

/-- Entropy and both transverse shear modes travel at the same positive velocity
on the physical branch. -/
theorem advected_modes (z a b : ℝ) :
    flux (m.mode (-5*m.T*z,0,z,a,b)) = m.u • momentsY (m.mode (-5*m.T*z,0,z,a,b)) := by
  rw [mode_flux,mode_moments]
  simp only [toLab,cFlux,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem physical_moments : momentsY m.M =
    (m.mass,m.u*m.mass,(m.u^2+3*m.T)*m.mass,0,0) := by
  rw [← mode_eq_M,mode_moments]
  simp only [toLab,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

def wave (c : ℝ) := m.mode (0,-c/(m.T*m.mass),1/(3*m.T*m.mass),0,0)

lemma wave_kernel (c : ℝ) : L m.M (m.wave c) = 0 := m.L_tangent _

theorem wave_moments (c : ℝ) : momentsY (m.wave c) =
    (1,m.u-c,m.u^2-2*c*m.u+5*m.T,0,0) := by
  rw [wave,mode_moments]
  simp only [toLab,Prod.mk.injEq]
  have ht := m.T_pos
  have hρ := m.mass_pos
  exact ⟨by field_simp; ring,by field_simp; ring,by field_simp; ring,by ring,by ring⟩

theorem wave_flux (c : ℝ) (hc : 3*c^2 = 5*m.T) :
    flux (m.wave c) = (m.u-c) • momentsY (m.wave c) := by
  rw [wave_moments,wave,mode_flux]
  simp only [cFlux,toLab,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  have ht := m.T_pos
  have hρ := m.mass_pos
  refine ⟨by field_simp; ring,?_,?_,by ring,by ring⟩
  · field_simp
    linear_combination -hc
  · field_simp
    linear_combination -2*m.u * hc

end Gas

lemma sonic_wave : sonic.wave sonicSpeed = rStar := by
  rw [Gas.wave,sonic_mass,sonic_T]
  simp only [mul_one,div_one]
  rfl

theorem sonic_pair_value : pairing zStar (momentsY rStar) = 10/3 := by
  rw [← sonic_wave,Gas.wave_moments,zStar_eq,sonic_T,sonic_u]
  simp only [pairing]
  linear_combination speed_squared

def sigmaStar := (10/3) / DStar
lemma sigmaStar_pos : 0 < sigmaStar := div_pos (by norm_num) DStar_pos

theorem acoustic_crossing (b : Lifting) (hb : ∀ q, moments (b q) = q)
    (m : Gas) (c : ℝ) (hc : 3*c^2 = 5*m.T) :
    acoustic b ((L m.M - L sonic.M : VelocityOp) (m.wave c)) =
      (m.u-c) * (pairing zStar (momentsY (m.wave c)) / DStar) := by
  change acoustic b (L m.M (m.wave c) - L sonic.M (m.wave c)) = _
  rw [map_sub (acoustic b),m.wave_kernel,map_zero,acoustic_L b hb,m.wave_flux c hc]
  have he : pairing zStar ((m.u-c) • momentsY (m.wave c)) =
      (m.u-c) * pairing zStar (momentsY (m.wave c)) := map_smul (pairWith zStar) _ _
  rw [he]
  ring

end Shock.Fredholm
