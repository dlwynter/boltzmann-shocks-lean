import Shock.Cut
import OAI.MathematicalPhysics.Boltzmann.Collision.VelocityFourierMultiplier

/-! Disintegrate a pair in relative polar coordinates at fixed sum w.
The final real coordinate s is minus the inner product of the pair.
At s=0 the radius is ‖w‖/2, and the Jacobian is ‖w‖/4. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

theorem square_radial {h : ℝ → ℝ≥0∞} (hm : Measurable h) (c : ℝ) :
    (∫⁻ r : Ioi (0:ℝ), h r ∂Measure.volumeIoiPow 2) =
    ∫⁻ s, ENNReal.ofReal (Real.sqrt (s+c)/2) * h (Real.sqrt (s+c)) := by
  let k (s : ℝ) := ENNReal.ofReal (Real.sqrt s/2) * h (Real.sqrt s)
  have hh : (∫⁻ s, ENNReal.ofReal (Real.sqrt (s+c)/2) * h (Real.sqrt (s+c))) =
      ∫⁻ s, k s := lintegral_add_right_eq_self k c
  have he : (Ioi (0:ℝ)).indicator k = k := by
    ext s
    by_cases hs : s ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hs]
    rw [indicator_of_notMem hs]
    simp [k,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hs)]
  have hi : (fun r : ℝ => r^2) '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact pow_pos (show 0 < r from hr) _
    intro hs
    exact ⟨Real.sqrt s,Real.sqrt_pos_of_pos hs,Real.sq_sqrt (le_of_lt hs)⟩
  have hd (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun r : ℝ => r^2) (2*r) (Ioi (0:ℝ)) r := by
    simpa [Pi.pow_def] using! ((hasDerivAt_id' r).pow 2).hasDerivWithinAt (s := Ioi 0)
  have hj : InjOn (fun r : ℝ => r^2) (Ioi (0:ℝ)) := fun _ hr _ hs h =>
    (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).mp h
  have hx := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hj k
  rw [hi,← lintegral_indicator measurableSet_Ioi,he] at hx
  rw [hh,hx,Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul (g := fun r : Ioi (0:ℝ) => h r) (f := fun r : Ioi (0:ℝ) => ENNReal.ofReal ((r:ℝ)^2)) _
    (by fun_prop) (hm.comp measurable_subtype_coe)]
  refine (lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
    (fun r => ENNReal.ofReal (r^2) * h r)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  unfold k
  rw [Real.sqrt_sq hp.le,abs_of_pos (by positivity),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),show 2*r*(r/2) = r^2 by ring]

abbrev ShellPoint := (V × S) × ℝ
def shellBase : Measure ShellPoint := ((volume : Measure V).prod sphereArea).prod volume
def half (w : V) : V := (1/2:ℝ) • w
def radius (w : V) (s : ℝ) := Real.sqrt (s + ‖half w‖^2)
def pair (w x : V) := (half w + x,half w - x)
def shellPair (z : ShellPoint) := pair z.1.1 (radius z.1.1 z.2 • (z.1.2 : V))
def jac (z : ShellPoint) := radius z.1.1 z.2 / 2
def shellVol := shellBase.withDensity (fun z => ENNReal.ofReal (jac z))

theorem jac_nonneg (z) : 0 ≤ jac z := by unfold jac radius; positivity
@[fun_prop] theorem continuous_jac : Continuous jac := by unfold jac radius half; fun_prop
@[fun_prop] theorem continuous_shellPair : Continuous shellPair := by
  unfold shellPair pair radius half; fun_prop

theorem lintegral_pair {H : V × V → ℝ≥0∞} (hm : Measurable H) :
    (∫⁻ p, H p) = ∫⁻ w, ∫⁻ x, H (pair w x) := by
  rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]
  have ha (p : V) : (∫⁻ q, H (p,q)) = ∫⁻ w, H (p,w-p) :=
    (lintegral_sub_right_eq_self (fun q => H (p,q)) p).symm
  simp_rw [ha]
  rw [lintegral_lintegral_swap (by exact (hm.comp (by fun_prop)).aemeasurable :
    AEMeasurable (Function.uncurry fun p w => H (p,w-p)) (volume.prod volume))]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_add_left_eq_self (fun p => H (p,w-p)) (half w)]
  apply lintegral_congr
  intro x
  rw [pair,show w-(half w+x) = half w-x by unfold half; module]

theorem lintegral_shell {H : V × V → ℝ≥0∞} (hm : Measurable H) :
    (∫⁻ z, H (shellPair z) ∂shellVol) = ∫⁻ p, H p := by
  rw [shellVol,lintegral_withDensity_eq_lintegral_mul (g := fun z => H (shellPair z)) _ continuous_jac.measurable.ennreal_ofReal
    (hm.comp continuous_shellPair.measurable),lintegral_pair hm]
  have hk : Measurable (fun z => ENNReal.ofReal (jac z) * H (shellPair z)) :=
    continuous_jac.measurable.ennreal_ofReal.mul (hm.comp continuous_shellPair.measurable)
  simp only [Pi.mul_apply,shellBase]
  rw [lintegral_prod _ hk.aemeasurable,lintegral_prod _ hk.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro w
  rw [lintegral_velocity_polar (F := fun x => H (pair w x)) (hm.comp (by unfold pair; fun_prop))]
  apply lintegral_congr
  intro n
  exact (square_radial (h := fun r => H (pair w (r • (n : V))))
    (hm.comp (by unfold pair; fun_prop)) (‖half w‖^2)).symm

theorem shell_preserving : MeasurePreserving shellPair shellVol volume := by
  refine ⟨continuous_shellPair.measurable,?_⟩
  ext s hs
  have he := lintegral_shell (H := s.indicator (1 : V × V → ℝ≥0∞)) (measurable_const.indicator hs : Measurable (s.indicator (1 : V × V → ℝ≥0∞)))
  rw [lintegral_indicator_one hs] at he
  rw [Measure.map_apply continuous_shellPair.measurable hs,← lintegral_indicator_one
    (continuous_shellPair.measurable hs)]
  refine Eq.trans (lintegral_congr fun z => ?_) he
  by_cases hz : shellPair z ∈ s
  · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ shellPair ⁻¹' s from hz)]; rfl
  rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ shellPair ⁻¹' s from hz)]

end Shock
