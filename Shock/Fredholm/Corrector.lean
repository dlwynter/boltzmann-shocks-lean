import Shock.Fredholm.VelocityRange

/-! Normalized acoustic vector, its moment-free corrector and strict dissipation. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma pairing_zero (p : Moments) : pairing p 0 = 0 := by simp [pairing]
lemma source_neg (g : Velocity) (v : V) : source (-g) v = -source g v := neg_div _ _

namespace Gas
variable (m : Gas)

theorem flux_symmetric (p q : Moments) :
    pairing p (flux (m.tangent q)) = pairing q (flux (m.tangent p)) := by
  change pairing p (moments (transport _)) = pairing q (moments (transport _))
  rw [← (integral_pairing _ _).2,← (integral_pairing _ _).2]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [transport_physical,transport_physical,tangent_apply,tangent_apply]
  ring

lemma tangent_forcing (p : Moments) :
    ∃ N, ∀ v, |source (transport (m.tangent p)) v| ≤ N * warm8 m.b m.center v := by
  let r : Gas := ⟨1,m.b/4,m.u,zero_lt_one,div_pos m.rate_pos (by norm_num)⟩
  refine ⟨m.A * ‖r.tangent p‖,fun v => ?_⟩
  have hh : |axial v| ≤ W v := ((abs_axial_le_norm _).trans (norm_le_E v)).trans
    (by unfold W; exact le_self_pow₀ (one_le_E v) (by decide))
  have hm : |axial v| * |m.q v * polynomial p v| ≤ ‖r.tangent p‖ := by
    refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
    have he := physical_bound (r.tangent p) v
    rw [tangent_apply] at he
    exact he
  rw [transport_physical,tangent_apply,μ_q,warm_q]
  have hq := m.q_pos v
  have hA := m.pos
  rw [show axial v * (m.A * m.q v ^ 4 * polynomial p v) =
    m.A * (axial v * (m.q v * polynomial p v)) * m.q v ^ 3 by ring,
    abs_mul,abs_of_pos (pow_pos hq 3),abs_mul,abs_of_pos hA,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hA.le) (by positivity)

theorem corrector_control (p : Moments) (f : Velocity) (he : -L m.M f = transport (m.tangent p)) :
    ∃ C, m.Controlled C f := by
  obtain ⟨N,hN⟩ := m.tangent_forcing p
  obtain ⟨B,_,hg⟩ := gaussian_bootstrap m.pos m.rate_pos m.center (fun _ => physical f)
    (fun _ => source (transport (m.tangent p))) (fun _ => continuous_const)
    (norm_nonneg f) (fun _ => physical_bound f) (fun _ => hN) (by
      intro t v
      have hz := congrArg (fun g => source g v) he
      rw [source_neg,source_L,funext m.M_apply] at hz
      rw [← hz,μ]
      rw [show linearPart (maxwell8 m.A m.b m.center) (physical f) v +
          -(linearPart (maxwell8 m.A m.b m.center) (physical f) v - frequency8 (maxwell8 m.A m.b m.center) v * physical f v) -
          frequency8 (maxwell8 m.A m.b m.center) v * physical f v = 0 by ring]
      exact hasDerivAt_const t (axial v * physical f v))
  exact ⟨B/m.A,m.controlled_of_warm _ (hg 0)⟩

theorem corrector_dissipation (p : Moments) (f : Velocity)
    (he : -L m.M f = transport (m.tangent p)) :
    pairing p (flux f) = m.D f f := by
  change pairing p (moments (transport f)) = _
  rw [← (integral_pairing _ _).2,D,← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with v
  have hz := congrArg (fun g => source g v) he
  rw [source_neg,transport_physical,tangent_apply] at hz
  rw [probe,← neg_mul,hz,transport_physical,← m.ratio_apply f v]
  ring

theorem corrector_positive (p : Moments) (f : Velocity)
    (he : -L m.M f = transport (m.tangent p)) (hn : m.tangent p ≠ 0) :
    0 < pairing p (flux f) := by
  obtain ⟨C,hc⟩ := m.corrector_control p f he
  rw [m.corrector_dissipation p f he]
  refine hc.nonneg.lt_of_ne (fun h => hn (transport_injective ?_))
  rw [← he,m.L_zero_of_invariant (hc.invariant h.symm),map_zero]
  exact (velocity_neg_zero _).mpr rfl

end Gas

lemma sonic_u : sonic.u = sonicSpeed := mul_one _
lemma sonic_T : sonic.T = 1 := normalized_T zero_lt_one zero_lt_one
lemma sonic_mass : sonic.mass = 1 := normalized_mass zero_lt_one zero_lt_one
lemma sonic_eq : 3*sonic.u^2 = 5*sonic.T := by rw [sonic_u,sonic_T,speed_squared]; norm_num

def zStar := sonic.coeff (0,-sonicSpeed,1/3,0,0)
def rStar := sonic.tangent zStar
def dStar := transport rStar
def uStar := sonic.micro dStar
def DStar := pairing zStar (flux uStar)

lemma zStar_eq : zStar = (4*sonicSpeed^2/3,-5*sonicSpeed/3,1/3,0,0) := by
  simp only [zStar,Gas.coeff,sonic_u,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

lemma rStar_scale : rStar = (1/3:ℝ) • sonic.soundMode := by
  rw [← sonic.mode_scale]
  change sonic.mode (0,-sonicSpeed,1/3,0,0) = _
  rw [sonic_u,show -3*sonicSpeed*(1/3) = -sonicSpeed by ring]

lemma rStar_mass : density rStar = 1 := by
  change density (sonic.mode (0,-sonicSpeed,1/3,0,0)) = _
  rw [sonic.mode_density,sonic_T,sonic_mass]
  norm_num

lemma rStar_ne : rStar ≠ 0 := by
  intro h
  have hh := rStar_mass
  rw [h,map_zero] at hh
  exact zero_ne_one hh

lemma rStar_flux : flux rStar = 0 := by
  rw [rStar_scale,map_smul flux,sonic.soundMode_flux sonic_eq,smul_zero]

lemma sonic_left (p : Moments) : pairing zStar (flux (sonic.tangent p)) = 0 := by
  rw [sonic.flux_symmetric]
  change pairing p (flux rStar) = 0
  rw [rStar_flux,pairing_zero]

theorem corrector_eq : momentsY uStar = 0 ∧ -L sonic.M uStar = dStar :=
  sonic.micro_spec dStar rStar_flux

theorem sonic_dissipation :
    DStar = sonic.D uStar uStar ∧ 0 < DStar :=
  ⟨sonic.corrector_dissipation zStar uStar corrector_eq.2,
    sonic.corrector_positive zStar uStar corrector_eq.2 rStar_ne⟩

end Shock.Fredholm
