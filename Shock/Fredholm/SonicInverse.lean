import Shock.Fredholm.ExtendedCriterion

/-! Inversion with the normalized acoustic mode removed. -/
noncomputable section
open Filter Set Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def shiftCoefficient (b : Lifting) : VelocityOp :=
  (show VelocityOp from b.comp moments) + acousticShift b

theorem compact_shiftCoefficient (b : Lifting) : IsCompactOperator (shiftCoefficient b) := by
  have hc := compact_via_moments (Y := Velocity) b moments
  have hr := compact_rank_one (X := Velocity) (Y := Velocity) (acoustic b) dStar
  exact compact_sum (X := Velocity) (Y := Velocity) _ _ hc hr

theorem shifted_end (b : Lifting) : correctedEnd sonic.M (shiftCoefficient b) = shifted b := by
  apply ContinuousLinearMap.ext
  intro f
  change b (flux f) + amplitude b f • dStar - L sonic.M f =
    b (flux f) - L sonic.M f + amplitude b f • dStar
  exact add_sub_right_comm (b (flux f)) (amplitude b f • dStar) (L sonic.M f)

lemma amplitude_soundMode (b : Lifting) : amplitude b sonic.soundMode = 3 := by
  have h := amplitude_unit b
  rw [rStar_scale,map_smul (amplitude b),smul_eq_mul] at h
  linarith

lemma shifted_eq_core (b : Lifting) {g : Velocity} (h : amplitude b g = 0) :
    shifted b g = coefficient b sonic.M g := by
  have hz : (0:ℝ) • dStar = 0 := zero_smul ℝ dStar
  rw [shifted_apply,h,hz]
  exact add_zero _

theorem shifted_regular (b : Lifting) (hb : ∀ q, moments (b q) = q) : regular (shifted b) := by
  intro h he
  have hp (x : ℝ) : amplitude b (h x) = 0 := by
    apply bounded_homogeneous (onPaths (X := Velocity) (Z := ℝ) (amplitude b) h) _ x
    intro t
    have hd := clm_derivative (Y := Velocity) (Z := ℝ) (acoustic b) (he t)
    rw [map_neg (acoustic b),acoustic_shifted b hb] at hd
    exact hd
  have hh : Entire (Y := Velocity) (Z := Velocity) transport (coefficient b sonic.M) h := by
    intro x
    have ht := he x
    rw [shifted_eq_core b (hp x)] at ht
    exact ht
  obtain ⟨r,hr⟩ := (sonic.sonic_liouville b hb (sonic_u.symm ▸ sonicSpeed_pos)
    sonic_eq h).mp hh
  have h₀ := hp 0
  rw [hr,map_smul (amplitude b),smul_eq_mul,amplitude_soundMode] at h₀
  have heq : r = 0 := by linarith
  apply BoundedContinuousFunction.ext
  intro x
  rw [hr,heq]
  exact zero_smul ℝ _

abbrev shiftedLine (b : Lifting) := kinetic (frozenOp (shifted b))
abbrev sonicLine (b : Lifting) := kinetic (frozenOp (coefficient b sonic.M))

theorem shifted_inverse (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    (shiftedLine b).IsInvertible := by
  have ht := corrected_constant_iff sonic.active (compact_shiftCoefficient b)
  rw [shifted_end] at ht
  exact ht.mpr (shifted_regular b hb)

lemma shifted_line_apply (b : Lifting) (h : KineticDomain) (x : ℝ) :
    shiftedLine b h x = derivative h x + shifted b (position h x) :=
  rfl

theorem amplitude_derivative (b : Lifting) (h : KineticDomain) (x : ℝ) :
    HasDerivAt (fun t => amplitude b (position h t)) (acoustic b (derivative h x)) x :=
  clm_derivative (Y := Velocity) (Z := ℝ) (acoustic b)
    (graph_deriv (Y := Velocity) (Z := Velocity) transport h x)

def TransversePath (b : Lifting) (h : KineticDomain) : Prop :=
  ∀ x, amplitude b (position h x) = 0

def TransverseSource (b : Lifting) (g : KineticPath) : Prop := ∀ x, acoustic b (g x) = 0

theorem transverse_shift (b : Lifting) (hb : ∀ q, moments (b q) = q)
    (h : KineticDomain) (hg : TransverseSource b (shiftedLine b h)) : TransversePath b h := by
  intro x
  apply bounded_homogeneous (onPaths (X := Velocity) (Z := ℝ) (amplitude b) (position h).toBCF) _ x
  intro t
  have ht := hg t
  rw [shifted_line_apply,map_add (acoustic b),acoustic_shifted b hb,add_eq_zero_iff_eq_neg] at ht
  exact ht ▸ amplitude_derivative b h t

theorem transverse_line (b : Lifting) {h : KineticDomain} (hh : TransversePath b h) :
    shiftedLine b h = sonicLine b h := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [shifted_line_apply,shifted_eq_core b (hh x)]
  rfl

theorem transverse_inverse (b : Lifting) (hb : ∀ q, moments (b q) = q)
    (g : KineticPath) (hg : TransverseSource b g) :
    ∃! h : KineticDomain, TransversePath b h ∧ sonicLine b h = g := by
  have hi := shifted_inverse b hb
  let h := (shiftedLine b).inverse g
  have he : shiftedLine b h = g := hi.self_apply_inverse g
  have ht := transverse_shift b hb h (by rw [he]; exact hg)
  refine ⟨h,⟨ht,(transverse_line b ht).symm.trans he⟩,?_⟩
  rintro k ⟨hk,he'⟩
  apply hi.bijective.1
  rw [transverse_line b hk,he,he']

end Shock.Fredholm
