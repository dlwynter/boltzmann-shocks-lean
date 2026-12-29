import Shock.Classify
import Shock.Compact
import Shock.GainRegular
import Shock.Damped
import Shock.SecondLaw

/-! Uniform local regularity by comparison of two flights. The stationary
frequency is used at its original value. -/
noncomputable section
open MeasureTheory Filter Set Topology HardSpheres
namespace Shock

theorem Profile.entire {F : Path} {m : ℝ} (h : Profile m F) : Entire m F := by
  have he := h.toEquation.entropy h.nonneg
  have hr := he.rigid h.nonneg h.toSigned.fluxes
  refine ⟨h.toEquation,h.nonneg,h.toSigned.fluxes,he,?_,hr⟩
  rcases lt_or_ge 1 m with hm|hm
  · exact Or.inr (Or.inr ⟨hm,h.upstream,h.downstream⟩)
  have hs : right m = left m := by
    have hc : compression m = 1 := by norm_num [compression,max_eq_left hm]
    have ht : temperature m = 1 := by norm_num [temperature,max_eq_left hm]
    simp [left,right,hc,ht]
  have hc (x) : entropyFlux (F x) = entropyFlux (left m) :=
    le_antisymm (h.entropy_bounds x).2 (by rw [← hs]; exact (h.entropy_bounds x).1)
  exact (hr (fun x => (hc x).trans (hc 0).symm)).imp_right Or.inl

theorem sonic_unique {F : Path} (hf : Profile 1 F) : F = sonic :=
  BoundedContinuousFunction.ext hf.entire.sonic_eq

theorem compactness_of_estimates {M : ℝ} (hm : UniformMoments M) (he : UniformHolder M) :
    LocalProfileCompactness M ∧ CompactPhased M ∧ SonicLimit M := by
  have h := hm.compactness he second_law
  exact ⟨h,h.isCompact_phased_profiles,h.sonic_limit⟩

theorem shift_distance (x y : ℝ) (v w : V) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (|(x-axial v*t) - (y-axial w*t)| + ‖v-w‖) ≤
      Real.sqrt (|x-y|+‖v-w‖) * (1+t) := by
  have h : |axial v - axial w| ≤ ‖v-w‖ := abs_axial_le_norm (v-w)
  have ha : |(x-axial v*t)-(y-axial w*t)| ≤ |x-y| + ‖v-w‖ * t := by
    rw [show x-axial v*t-(y-axial w*t) = (x-y)-(axial v-axial w)*t by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right h ht
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [ha,show 0 ≤ |x-y| * t by positivity,show 0 ≤ ‖v-w‖*t by positivity,
    show 0 ≤ (|x-y| + ‖v-w‖)*t^2 by positivity]

def holderCost (B R c : ℝ) := ((1+B)*incrementCost B R)/c*(1+1/c)

theorem Profile.holder_one {F : Path} {m B R c : ℝ} (hf : Profile m F)
    (hb : ‖F‖ ≤ B) (hc : 0 < c) (hl : ∀ x v, c ≤ frequency8 (phys (F x)) v)
    (x y : ℝ) (v w : V) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    phys (F x) v - phys (F y) w ≤ holderCost B R c * Real.sqrt (|x-y|+‖v-w‖) := by
  let X (t) := x - axial v*t
  let Y' (t) := y - axial w*t
  let f (t) := phys (F (X t)) v
  let g (t) := phys (F (Y' t)) w
  let r (t) := frequency8 (phys (F (X t))) v
  let k (t) := GainV (phys (F (X t))) v - GainV (phys (F (Y' t))) w +
    (frequency8 (phys (F (Y' t))) w - r t) * g t
  let D := (1+B)*incrementCost B R * Real.sqrt (|x-y|+‖v-w‖)
  have hB := (norm_nonneg _).trans hb
  have hi := incrementCost_nn hB ((norm_nonneg _).trans hv)
  have hu (x v) : phys (F x) v ≤ B :=
    (le_mul_of_one_le_left (hf.nonneg x v) (one_le_W _)).trans ((hf.bound x v).trans hb)
  have hz (t) : (f-g) t ≤ B :=
    (sub_le_self _ (hf.nonneg (Y' t) w)).trans (hu _ _)
  have hr : Continuous r := (continuous_frequency v).comp
    (F.continuous.comp (show Continuous X by unfold X; fun_prop))
  have hd (t) : HasDerivAt (f-g) (r t * (f-g) t - k t) t := by
    convert (hf.toEquation.along x t v).sub (hf.toEquation.along y t w) using 1
    simp only [Pi.sub_apply,f,g,k,r,X,Y']
    ring
  have hk (t) (ht : 0 ≤ t) : k t ≤ D*(1+t) := by
    let a := GainV (phys (F (X t))) v - GainV (phys (F (Y' t))) w
    let b := frequency8 (phys (F (X t))) v - frequency8 (phys (F (Y' t))) w
    have he : k t = a - b * g t := by unfold k a b r; ring
    have hh : |a| + |b| ≤ incrementCost B R * (Real.sqrt (|x-y|+‖v-w‖)*(1+t)) :=
      (hf.source_increment hb hv hw (X t) (Y' t)).trans
        (mul_le_mul_of_nonneg_left (shift_distance x y v w ht) hi)
    have hg : |g t| ≤ B := (abs_of_nonneg (hf.nonneg _ _)).trans_le (hu _ _)
    rw [he]
    have h₁ := (le_abs_self (a-b*g t)).trans (abs_sub _ _)
    rw [abs_mul] at h₁
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+B by positivity),
      mul_le_mul_of_nonneg_left hg (abs_nonneg b),h₁,abs_nonneg b,
      mul_nonneg hB (abs_nonneg a)]
  have H := damped_comparison hc (show 0 ≤ D by unfold D; positivity)
    hB hz hr (fun t => hl (X t) v) hk hd
  simp only [Pi.sub_apply,f,g,X,Y',mul_zero,sub_zero] at H
  exact H.trans_eq (by unfold D holderCost; ring)

theorem UniformWeight8.holder {M : ℝ} (h : UniformWeight8 M) : UniformHolder M := by
  obtain ⟨c,hc,hν⟩ := h.moments_density.1.floor
  obtain ⟨B,hB,hb⟩ := h
  intro R hr
  have hi := incrementCost_nn hB.le hr.le
  refine ⟨holderCost B R c + 1,by unfold holderCost; positivity,?_⟩
  intro m hm F hf x y v w hv hw
  have hl (x v) : c ≤ frequency8 (phys (F x)) v :=
    (le_mul_of_one_le_right hc.le (one_le_bracket v)).trans
      (hν m hm F hf _ (by unfold slices; simp) v)
  have ht := hf.holder_one (R := R) (hf.norm_le hB.le (hb m hm F hf)) hc hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.sqrt_nonneg _))
  have hh := ht y x w v hw hv
  rw [abs_sub_comm y x,norm_sub_rev w v] at hh
  exact abs_sub_le_iff.mpr ⟨ht _ _ _ _ hv hw,hh⟩

theorem UniformWeight8.conclusions {M : ℝ} (h : UniformWeight8 M) :
    UniformMoments M ∧ NoColdConcentration M ∧ FrequencyBounds M ∧ CommonTails M ∧
    UniformHolder M ∧ LocalProfileCompactness M ∧ CompactPhased M ∧ SonicLimit M :=
  ⟨h.moments_density.1,h.moments_density.2,frequency_bounds_of_moments
    h.moments_density.1 h.moments_density.2,h.tails,h.holder,
    compactness_of_estimates h.moments_density.1 h.holder⟩

theorem compactness_of_moment_density {M : ℝ} (hm : UniformMoments M)
    (hd : NoColdConcentration M) :
    UniformWeight8 M ∧ FrequencyBounds M ∧ CommonTails M ∧ UniformHolder M ∧
    LocalProfileCompactness M ∧ CompactPhased M ∧ SonicLimit M := by
  have h := hm.weight hd
  exact ⟨h,h.conclusions.2.2⟩

end Shock
