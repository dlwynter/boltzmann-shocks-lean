import Shock.Fredholm.Corrector

/-! A bounded left null functional on the entire polynomially weighted source space. -/
noncomputable section
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def pairWith (p : Moments) : Functional Moments :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Moments) (F' := ℝ)
    { toFun := pairing p
      map_add' := by
        intro x y
        simp only [pairing,Prod.fst_add,Prod.snd_add]
        ring
      map_smul' := by
        intro a x
        simp only [pairing,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
        ring }

lemma pairWith_apply (p q : Moments) : pairWith p q = pairing p q := rfl

def sourceProjection (b : Lifting) : VelocityOp := (show VelocityOp from ContinuousLinearMap.id ℝ Velocity) - (show VelocityOp from b.comp moments)

def acoustic (b : Lifting) : Functional Velocity :=
  DStar⁻¹ • ((pairWith zStar).comp (flux.comp (sonic.micro.comp (sourceProjection b))) -
    (pairWith zStar).comp moments)

def amplitude (b : Lifting) : Functional Velocity := (acoustic b).comp transport

lemma acoustic_apply (b : Lifting) (g : Velocity) :
    acoustic b g = (pairing zStar (flux (sonic.micro (g - b (moments g)))) -
      pairing zStar (moments g)) / DStar := by
  rw [div_eq_inv_mul]; rfl

lemma DStar_pos : 0 < DStar := sonic_dissipation.2

lemma velocity_sub_zero (g : Velocity) : g - 0 = g := sub_zero g
lemma velocity_sub_cancel (g h : Velocity) : g - h - g = -h := sub_right_comm g h g |>.trans
  (by rw [velocity_sub_self,velocity_zero_sub])

theorem acoustic_unit (b : Lifting) : acoustic b dStar = 1 := by
  have hz : moments dStar = 0 := rStar_flux
  rw [acoustic_apply,hz,map_zero,velocity_sub_zero,pairing_zero,sub_zero]
  exact div_self DStar_pos.ne'

theorem amplitude_unit (b : Lifting) : amplitude b rStar = 1 := acoustic_unit b

theorem acoustic_lift (b : Lifting) (hb : ∀ q, moments (b q) = q) (q : Moments) :
    acoustic b (b q) = -pairing zStar q / DStar := by
  rw [acoustic_apply,hb,velocity_sub_self,map_zero,map_zero,pairing_zero,zero_sub]

theorem acoustic_null (b : Lifting) (hb : ∀ q, moments (b q) = q) (f : Velocity) :
    acoustic b (coefficient b sonic.M f) = 0 := by
  obtain ⟨p,hp⟩ := sonic.micro_mod_tangent f
  have he := sonic_left p
  rw [← hp,map_sub flux] at he
  change pairWith zStar (flux _ - flux f) = 0 at he
  rw [map_sub (pairWith zStar),pairWith_apply,pairWith_apply] at he
  rw [acoustic_apply,projected_coefficient b hb,coefficient_apply,velocity_sub_cancel,he,zero_div]

theorem sonic_kernel (b : Lifting) : coefficient b sonic.M rStar = 0 := by
  rw [coefficient_apply,rStar_flux,map_zero]
  have he : L sonic.M rStar = 0 := sonic.L_tangent zStar
  rw [he,velocity_sub_zero]

theorem acoustic_L (b : Lifting) (hb : ∀ q, moments (b q) = q) (f : Velocity) :
    acoustic b (L sonic.M f) = -pairing zStar (flux f) / DStar := by
  have he := acoustic_null b hb f
  rw [coefficient_apply,map_sub (acoustic b),sub_eq_zero,acoustic_lift b hb] at he
  exact he.symm

def acousticShift (b : Lifting) : VelocityOp := (acoustic b).smulRight dStar
def shifted (b : Lifting) : VelocityOp := coefficient b sonic.M + (show VelocityOp from (acousticShift b).comp transport)
def perp (b : Lifting) : VelocityOp := (show VelocityOp from ContinuousLinearMap.id ℝ Velocity) - acousticShift b

theorem shifted_apply (b : Lifting) (f : Velocity) :
    shifted b f = coefficient b sonic.M f + amplitude b f • dStar := rfl

theorem acoustic_shifted (b : Lifting) (hb : ∀ q, moments (b q) = q) (f : Velocity) :
    acoustic b (shifted b f) = amplitude b f := by
  rw [shifted_apply,map_add (acoustic b),acoustic_null b hb,map_smul (acoustic b),
    acoustic_unit,smul_eq_mul,mul_one,zero_add]

theorem acoustic_perp (b : Lifting) (g : Velocity) : acoustic b (perp b g) = 0 := by
  change acoustic b (g - acoustic b g • dStar) = 0
  rw [map_sub (acoustic b),map_smul (acoustic b),acoustic_unit,smul_eq_mul,mul_one,sub_self]

theorem perp_dStar (b : Lifting) : perp b dStar = 0 := by
  change dStar - acoustic b dStar • dStar = 0
  rw [acoustic_unit,one_smul ℝ dStar,velocity_sub_self]

end Shock.Fredholm
