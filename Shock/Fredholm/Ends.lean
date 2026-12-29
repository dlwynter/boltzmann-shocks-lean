import Shock.Fredholm.Sonic
import Shock.Fredholm.Algebra

/-! The physical monatomic end states, including the sonic limit. -/
noncomputable section
open HardSpheres
open scoped Real
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def normalizedGas (ρ u T : ℝ) (hρ : 0 < ρ) (hT : 0 < T) : Gas where
  A := ρ / (2 * π * T) ^ ((3:ℝ)/2)
  u := u
  b := (2*T)⁻¹
  pos := by positivity
  rate_pos := by positivity

lemma normalized_mass {ρ u T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    (normalizedGas ρ u T hρ hT).mass = ρ := by
  unfold Gas.mass Gas.base
  rw [MeasureTheory.integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (normalizedGas ρ u T hρ hT).rate_pos]
  simp only [finrank_euclideanSpace,Fintype.card_fin,normalizedGas,Nat.cast_ofNat]
  rw [div_inv_eq_mul,show π * (2*T) = 2*π*T by ring]
  exact div_mul_cancel₀ _ (by positivity)

lemma normalized_T {ρ u T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    (normalizedGas ρ u T hρ hT).T = T := by
  change (2*(2*T)⁻¹)⁻¹ = T
  field_simp

def sonicSpeed := Real.sqrt (5/3)
lemma speed_squared : sonicSpeed^2 = 5/3 := Real.sq_sqrt (by norm_num)
lemma sonicSpeed_pos : 0 < sonicSpeed := Real.sqrt_pos.2 (by norm_num)

def upstream (m : ℝ) := normalizedGas 1 (sonicSpeed*m) 1 zero_lt_one zero_lt_one

lemma downstreamDensity_pos (m : ℝ) (hm : 1 ≤ m) : 0 < downstreamDensity m := by
  have : 0 < m := by linarith
  unfold downstreamDensity
  positivity
lemma downstreamTemp_pos (m : ℝ) (hm : 1 ≤ m) : 0 < downstreamTemp m := by
  have : 0 < m := by linarith
  have : 0 < 5*m^2-1 := by nlinarith
  unfold downstreamTemp
  positivity

def downstream (m : ℝ) (hm : 1 ≤ m) :=
  normalizedGas (downstreamDensity m) (downstreamSpeed sonicSpeed m) (downstreamTemp m)
    (downstreamDensity_pos m hm) (downstreamTemp_pos m hm)

def sonic := upstream 1

theorem sonic_state : 0 < sonic.u ∧ 3*sonic.u^2 = 5*sonic.T := by
  have hu : sonic.u = sonicSpeed := mul_one _
  have ht : sonic.T = 1 := normalized_T zero_lt_one zero_lt_one
  rw [hu,ht,speed_squared]
  exact ⟨sonicSpeed_pos,by norm_num⟩

theorem end_flux_eq (m : ℝ) (hm : 1 < m) :
    flux (upstream m).M = flux (downstream m hm.le).M := by
  obtain ⟨ha,hb,hc,hd⟩ := end_flux sonicSpeed m speed_squared hm
  rw [Gas.physical_flux,Gas.physical_flux]
  unfold upstream downstream
  simp only [normalized_mass,normalized_T]
  change (sonicSpeed*m * 1,((sonicSpeed*m)^2+1)*1,sonicSpeed*m*((sonicSpeed*m)^2+5*1)*1,0,0) =
    (downstreamSpeed sonicSpeed m * downstreamDensity m,
      ((downstreamSpeed sonicSpeed m)^2+downstreamTemp m)*downstreamDensity m,
      downstreamSpeed sonicSpeed m*((downstreamSpeed sonicSpeed m)^2+5*downstreamTemp m)*
      downstreamDensity m,0,0)
  rw [hc]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simpa [mul_comm] using ha.symm
  · simpa [mul_comm] using hb.symm
  · simp only [mul_one]
    rw [← ha]
    ring

theorem end_speeds (m : ℝ) (hm : 1 < m) :
    (0 < (upstream m).u ∧ 5*(upstream m).T < 3*(upstream m).u^2) ∧
    (0 < (downstream m hm.le).u ∧ 3*(downstream m hm.le).u^2 < 5*(downstream m hm.le).T) := by
  have hc := sonicSpeed_pos
  have hm0 : 0 < m := by linarith
  have ht := downstreamTemp_pos m hm.le
  have hd := (end_flux sonicSpeed m speed_squared hm).2.2.2
  unfold upstream downstream
  simp only [normalized_T]
  change (0 < sonicSpeed*m ∧ 5*1 < 3*(sonicSpeed*m)^2) ∧
    0 < downstreamSpeed sonicSpeed m ∧ 3*(downstreamSpeed sonicSpeed m)^2 < 5*downstreamTemp m
  refine ⟨⟨by positivity,?_⟩,by unfold downstreamSpeed; positivity,?_⟩
  · rw [mul_pow,speed_squared]
    nlinarith
  · have hh : m^2+3 < 5*m^2-1 := by nlinarith
    apply lt_of_mul_lt_mul_right _ (by linarith [sq_nonneg m] : 0 ≤ 5*m^2-1)
    rw [hd]
    exact mul_lt_mul_of_pos_left hh (by positivity)

theorem end_kernels (m : ℝ) (hm : 1 < m) (b : Lifting) (hb : ∀ p, moments (b p) = p) :
    (∀ h : BVelocity, Entire (Y := Velocity) (Z := Velocity) transport
      (coefficient b (upstream m).M) h → h = 0) ∧
    (∀ h : BVelocity, Entire (Y := Velocity) (Z := Velocity) transport
      (coefficient b (downstream m hm.le).M) h → h = 0) := by
  obtain ⟨⟨hu,hup⟩,hd,hdn⟩ := end_speeds m hm
  exact ⟨(upstream m).nonsonic_liouville b hb hu hup.ne',
    (downstream m hm.le).nonsonic_liouville b hb hd hdn.ne⟩

end Shock.Fredholm
