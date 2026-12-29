import Shock.Fredholm.GaussianMoments

/-! Exact physical fluxes in a centered tangent basis. -/
noncomputable section
open HardSpheres MeasureTheory
namespace Shock.Fredholm.Gas
set_option backward.isDefEq.respectTransparency false
variable (m : Gas)

def coeff (p : Moments) : Moments :=
  (p.1 - m.u*p.2.1 + m.u^2*p.2.2.1,p.2.1 - 2*m.u*p.2.2.1,p.2.2.1,p.2.2.2)

def mode (p : Moments) := m.tangent (m.coeff p)

lemma coeff_onto : Function.Surjective m.coeff := by
  rintro ⟨x,y,z,a,b⟩
  refine ⟨(x + m.u*y + m.u^2*z,y + 2*m.u*z,z,a,b),?_⟩
  simp only [coeff,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

lemma mode_zero : m.mode 0 = 0 := by
  have h : m.coeff 0 = 0 := by simp [coeff]
  rw [mode,h]
  exact map_zero m.tangentMap

lemma axial_add_center (v : V) : axial (v + m.center) = m.u + axial v := by
  rw [add_comm,center,axial_shift]

lemma norm_add_center (v : V) :
    ‖v + m.center‖^2 = m.u^2 + 2*m.u*axial v + ‖v‖^2 := by
  rw [add_comm,center,axial_norm]

lemma transverse_add_center (v : V) (i : Fin 3) (hi : i ≠ 2) :
    (v+m.center) i = v i := by simp [center,normal,axis8,hi]

lemma mode_shift (p : Moments) (v : V) :
    physical (m.mode p) (v + m.center) = polynomial p v * m.base v := by
  have hh : m.μ (v + m.center) = m.base v := by
    rw [μ,maxwell8,add_sub_cancel_right]; rfl
  rw [mode,tangent_apply,hh]
  simp only [polynomial,coeff,axial_add_center,norm_add_center,
    m.transverse_add_center v 0 (by decide),m.transverse_add_center v 1 (by decide)]
  ring

lemma mode_density (p : Moments) :
    density (m.mode p) = (p.1 + 3*m.T*p.2.2.1) * m.mass := by
  rw [density_apply,← integral_add_right_eq_self (fun v => physical (m.mode p) v) m.center]
  simp_rw [mode_shift]
  exact (m.average_polynomial p).eq

def cFlux (p : Moments) : Moments :=
  (m.u*p.1 + m.T*p.2.1 + 3*m.u*m.T*p.2.2.1,
   m.T*p.1 + m.u*m.T*p.2.1 + 5*m.T^2*p.2.2.1,
   3*m.u*m.T*p.1 + 5*m.T^2*p.2.1 + 15*m.u*m.T^2*p.2.2.1,
   m.u*m.T*p.2.2.2.1, m.u*m.T*p.2.2.2.2)

def toLab (c : Moments) : Moments :=
  (c.1*m.mass, (m.u*c.1+c.2.1)*m.mass, (m.u^2*c.1+2*m.u*c.2.1+c.2.2.1)*m.mass,
    c.2.2.2.1*m.mass,c.2.2.2.2*m.mass)

lemma toLab_zero (c : Moments) : m.toLab c = 0 ↔ c = 0 := by
  rcases c with ⟨a,b,d,e,f⟩
  change (_ * _,_ * _,_ * _,_ * _,_ * _) = ((0:ℝ),0,0,0,0) ↔ _ = ((0:ℝ),0,0,0,0)
  simp only [Prod.mk.injEq,mul_eq_zero,m.mass_pos.ne',or_false]
  constructor
  · rintro ⟨rfl,hb,hd,rfl,rfl⟩
    simp at hb
    subst b
    simp_all
  rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp

theorem mode_flux (p : Moments) : flux (m.mode p) = m.toLab (m.cFlux p) := by
  have h₁ : m.Average (fun v => (m.u+axial v)*polynomial p v) (m.cFlux p).1 :=
    (((m.average_polynomial p).scale m.u).add (m.average_axial p)).congr
      (by intro v; ring) (by simp only [cFlux]; ring)
  have h₂ : m.Average (fun v => axial v*((m.u+axial v)*polynomial p v)) (m.cFlux p).2.1 :=
    (((m.average_axial p).scale m.u).add (m.average_axial2 p)).congr
      (by intro v; ring) (by simp only [cFlux]; ring)
  have h₃ : m.Average (fun v => ‖v‖^2*((m.u+axial v)*polynomial p v)) (m.cFlux p).2.2.1 :=
    (((m.average_radial p).scale m.u).add (m.average_mixed p)).congr
      (by intro v; ring) (by simp only [cFlux]; ring)
  have h (φ : V → ℝ) (a : ℝ)
      (ha : m.Average (fun v => φ (v+m.center)*((m.u+axial v)*polynomial p v)) a) :
      (∫ v, φ v * (axial v * physical (m.mode p) v)) = a * m.mass := by
    rw [← integral_add_right_eq_self (fun v => φ v * (axial v * physical (m.mode p) v)) m.center]
    simp_rw [mode_shift,axial_add_center,← mul_assoc]
    simpa only [← mul_assoc] using ha.eq
  rw [flux_apply]
  refine Prod.ext (h (fun _ => 1) _ ?_) (Prod.ext (h axial _ ?_)
    (Prod.ext (h (fun v => ‖v‖^2) _ ?_) (Prod.ext (h (fun v => v 0) _ ?_) (h (fun v => v 1) _ ?_))))
  · exact h₁.congr (by intro v; ring) rfl
  · apply ((h₁.scale m.u).add h₂).congr _ rfl
    intro v
    rw [axial_add_center]
    ring
  · apply (((h₁.scale (m.u^2)).add (h₂.scale (2*m.u))).add h₃).congr _ rfl
    intro v
    rw [norm_add_center]
    ring

  · apply (((m.average_transverse0 p).scale m.u).add (m.average_shear0 p)).congr
    · intro v
      rw [transverse_add_center _ _ _ (by decide)]
      ring
    simp only [cFlux]
    ring
  · apply (((m.average_transverse1 p).scale m.u).add (m.average_shear1 p)).congr
    · intro v
      rw [transverse_add_center _ _ _ (by decide)]
      ring
    simp only [cFlux]
    ring

theorem mode_zero_flux (p : Moments) : flux (m.mode p) = 0 ↔ m.cFlux p = 0 := by
  rw [mode_flux,toLab_zero]

lemma mode_eq_M : m.mode (1,0,0,0,0) = m.M := by simp [mode,coeff,M]

theorem physical_flux : flux m.M =
    (m.u*m.mass,(m.u^2+m.T)*m.mass,m.u*(m.u^2+5*m.T)*m.mass,0,0) := by
  rw [← mode_eq_M,mode_flux]
  simp only [toLab,cFlux,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem physical_density : density m.M = m.mass := by
  rw [← mode_eq_M,mode_density]
  ring

end Shock.Fredholm.Gas
