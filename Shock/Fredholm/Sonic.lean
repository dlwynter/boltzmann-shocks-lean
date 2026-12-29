import Shock.Fredholm.TangentFlux

/-! Exact classification by sonic speed in the kinetic spaces. -/
noncomputable section
open HardSpheres Filter Topology
namespace Shock.Fredholm.Gas
set_option backward.isDefEq.respectTransparency false
variable (m : Gas)

def soundMode := m.mode (0,-3*m.u,1,0,0)
lemma soundMode_nonzero : m.soundMode ≠ 0 := by
  intro he
  have h := m.mode_density (0,-3*m.u,1,0,0)
  change density m.soundMode = _ at h
  have hz : density 0 = 0 := map_zero density
  rw [he,hz] at h
  simp only [zero_add,mul_one] at h
  have := m.T_pos
  have := m.mass_pos
  exact (by positivity : 0 < 3*m.T*m.mass).ne h

lemma mode_scale (r : ℝ) : m.mode (0,-3*m.u*r,r,0,0) = r • m.soundMode := by
  have hh : m.coeff (0,-3*m.u*r,r,0,0) = r • m.coeff (0,-3*m.u,1,0,0) := by
    simp only [coeff,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring,by ring⟩
  unfold soundMode mode
  rw [hh]
  exact map_smul m.tangentMap r _

theorem null_flux_classification (hu : 0 < m.u) (p : Moments) :
    flux (m.mode p) = 0 ↔ p.1 = 0 ∧ p.2.1 = -3*m.u*p.2.2.1 ∧
      p.2.2.2.1 = 0 ∧ p.2.2.2.2 = 0 ∧ (3*m.u^2 = 5*m.T ∨ p.2.2.1 = 0) := by
  rw [mode_zero_flux]
  rcases p with ⟨x,y,z,a,b'⟩
  change m.cFlux (x,y,z,a,b') = ((0:ℝ),0,0,0,0) ↔ _
  simp only [cFlux,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,hc,hd,he⟩
    have hs := (mul_pos hu m.T_pos).ne'
    have hy : y = -3*m.u*z := by
      apply mul_left_cancel₀ (pow_ne_zero 2 m.T_pos.ne')
      linarith only [hc,congrArg (3*m.T*·) ha]
    have hx : x = 0 := by
      apply mul_left_cancel₀ hu.ne'
      rw [hy] at ha
      linarith only [ha]
    refine ⟨hx,hy,(mul_eq_zero.mp hd).resolve_left hs,(mul_eq_zero.mp he).resolve_left hs,?_⟩
    rw [hx,hy] at hb
    have h : (3*m.u^2-5*m.T)*z = 0 := by
      apply mul_left_cancel₀ m.T_pos.ne'
      linarith only [hb]
    rwa [mul_eq_zero,sub_eq_zero] at h
  rintro ⟨rfl,rfl,rfl,rfl,hz⟩
  refine ⟨by ring,?_,by ring,by ring,by ring⟩
  rcases hz with hz|rfl
  · linear_combination -m.T*z * hz
  ring

theorem soundMode_flux (hs : 3*m.u^2 = 5*m.T) : flux m.soundMode = 0 := by
  rw [soundMode,mode_zero_flux]
  change _ = ((0:ℝ),0,0,0,0)
  simp only [cFlux,Prod.mk.injEq]
  exact ⟨by ring,by linear_combination -m.T * hs,by ring,by ring,by ring⟩

theorem corrected_kernel (b : Lifting) (hb : ∀ p, moments (b p) = p) (hu : 0 < m.u)
    (h : BVelocity) :
    Entire (Y := Velocity) (Z := Velocity) transport (coefficient b m.M) h ↔
    ∃ r : ℝ, (3*m.u^2 = 5*m.T ∨ r = 0) ∧ ∀ x, h x = r • m.soundMode := by
  rw [corrected_liouville m b hb]
  constructor
  · rintro ⟨p,hp,hh⟩
    obtain ⟨⟨x,y,z,a,b'⟩,rfl⟩ := m.coeff_onto p
    obtain ⟨hx,hy,ha,hb',hz⟩ := (m.null_flux_classification hu (x,y,z,a,b')).mp hp
    change x = 0 at hx
    change y = -3*m.u*z at hy
    change a = 0 at ha
    change b' = 0 at hb'
    subst x y a b'
    exact ⟨z,hz,fun s => (hh s).trans (m.mode_scale z)⟩
  rintro ⟨r,hr,hh⟩
  refine ⟨m.coeff (0,-3*m.u*r,r,0,0), (m.null_flux_classification hu _).mpr ⟨rfl,rfl,rfl,rfl,hr⟩,?_⟩
  exact fun s => (hh s).trans (m.mode_scale r).symm

theorem nonsonic_liouville (b : Lifting) (hb : ∀ p, moments (b p) = p) (hu : 0 < m.u)
    (hs : 3*m.u^2 ≠ 5*m.T) (h : BVelocity)
    (he : Entire (Y := Velocity) (Z := Velocity) transport (coefficient b m.M) h) : h = 0 := by
  obtain ⟨r,hr,hh⟩ := (m.corrected_kernel b hb hu h).mp he
  obtain rfl := hr.resolve_left hs
  apply BoundedContinuousFunction.ext
  intro x
  exact (hh x).trans (zero_smul ℝ m.soundMode)

theorem sonic_liouville (b : Lifting) (hb : ∀ p, moments (b p) = p)
    (hu : 0 < m.u) (hs : 3*m.u^2 = 5*m.T) (h : BVelocity) :
    Entire (Y := Velocity) (Z := Velocity) transport (coefficient b m.M) h ↔
    ∃ r : ℝ, ∀ x, h x = r • m.soundMode := by
  simp only [m.corrected_kernel b hb hu,hs,true_or,true_and]

theorem sonic_not_fredholm (b : Lifting) (hb : ∀ p, moments (b p) = p)
    (hs : 3*m.u^2 = 5*m.T) {A : KineticField} {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) (hA : Tendsto A l (𝓝 (coefficient b m.M))) :
    ¬ (kinetic A).IsFredholm ∧
    ∀ p : Functional KineticDomain, ¬ ((kinetic A).prod p).IsFredholm := by
  have hn : ¬ ((kinetic A).prod phaseOnGraph).IsFredholm :=
    m.obstruction_with_phase b hb (p := m.coeff (0,-3*m.u,1,0,0)) (by simp [coeff]) (m.soundMode_flux hs)
      hl hA
  have he : ¬ (kinetic A).IsFredholm := fun h => hn ((border_iff _ _).mpr h)
  exact ⟨he,fun p h => he ((border_iff _ _).mp h)⟩

end Shock.Fredholm.Gas
