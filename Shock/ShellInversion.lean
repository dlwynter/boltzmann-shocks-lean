import Shock.Shell
import Mathlib.Analysis.Fourier.Inversion

/-! Invert only after the two velocity integrations. The possible
singularity at radius zero has zero Jacobian. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal FourierTransform
namespace Shock

abbrev directions := (volume : Measure V).prod sphereArea

def pull (H : V × V → ℂ) (z : ShellPoint) := jac z • H (shellPair z)
def tracePair (H : V × V → ℂ) (s : ℝ) := ∫ q, pull H (q,s) ∂directions

theorem pull_int {H : V × V → ℂ} (h : Integrable H) :
    Integrable (pull H) shellBase ∧ (∫ z, pull H z ∂shellBase) = ∫ p, H p := by
  have hh := shell_preserving.integrable_comp_of_integrable h
  have he : (∫ z, H (shellPair z) ∂shellVol) = ∫ p, H p := by
    have hp := integral_map (f := H) continuous_shellPair.measurable.aemeasurable
      (μ := shellVol) (by rw [shell_preserving.map_eq]; exact h.aestronglyMeasurable)
    rw [shell_preserving.map_eq] at hp
    exact hp.symm
  have hm := continuous_jac.measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂shellBase, ENNReal.ofReal (jac z) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  unfold shellVol at he hh
  rw [integral_withDensity_eq_integral_toReal_smul hm ht] at he
  rw [integrable_withDensity_iff_integrable_smul' hm ht] at hh
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (jac_nonneg _)] at he hh
  exact ⟨hh,he⟩

theorem shell_inner (z : ShellPoint) (hz : jac z ≠ 0) :
    ⟪(shellPair z).1,(shellPair z).2⟫ = -z.2 := by
  have h : 0 ≤ z.2 + ‖half z.1.1‖^2 := by
    by_contra! hh
    exact hz (by rw [jac,radius,Real.sqrt_eq_zero_of_nonpos hh.le,zero_div])
  let x := radius z.1.1 z.2 • (z.1.2 : V)
  have hx : ‖x‖ = radius z.1.1 z.2 := by
    unfold x radius
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mem_sphere_zero_iff_norm.mp z.1.2.property,mul_one]
  change ⟪half z.1.1+x,half z.1.1-x⟫ = _
  rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_comm x,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,radius,Real.sq_sqrt h]
  ring

def phasedPair (H : V × V → ℂ) (t : ℝ) (p : V × V) := wave t p.1 p.2 * H p

theorem phased_int {H : V × V → ℂ} (h : Integrable H) (t : ℝ) :
    Integrable (phasedPair H t) := by
  have hc : Continuous (fun p : V × V => wave t p.1 p.2) := by unfold wave; fun_prop
  apply h.norm.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards [] with p
  change ‖wave t p.1 p.2 * H p‖ ≤ ‖H p‖
  simp

theorem tracePair_fourier {H : V × V → ℂ} (h : Integrable H) (t : ℝ) :
    𝓕 (tracePair H) t = ∫ p, phasedPair H t p := by
  obtain ⟨hi,he⟩ := pull_int (phased_int h t)
  rw [Real.fourier_eq,← he,shellBase,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [tracePair,Circle.smul_def,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  by_cases hz : jac (q,s) = 0
  · simp [pull,hz]
  simp only [pull,phasedPair,wave,shell_inner _ hz,Complex.real_smul,Real.inner_apply,
    mul_neg]
  ring_nf

def tensor (f g : V → ℂ) (p : V × V) := f p.1 * g p.2

theorem tracePair_osc {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (tracePair (tensor f g)) = osc f g := by
  have hi : Integrable (tensor f g) := hf.mul_prod hg
  funext t
  rw [tracePair_fourier hi,Measure.volume_eq_prod,integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact phased_int hi t)]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [innerWave,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [phasedPair,tensor]
  ring

theorem tracePair_inversion {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf' : MemLp f 2 volume) (hg' : MemLp g 2 volume)
    (hc : ContinuousAt (tracePair (tensor f g)) 0) :
    (∫ t, osc f g t) = tracePair (tensor f g) 0 := by
  have hi : Integrable (tensor f g) := hf.mul_prod hg
  have ht : Integrable (tracePair (tensor f g)) :=
    (show Integrable (pull (tensor f g)) (directions.prod volume) from (pull_int hi).1).integral_prod_right
  have h' : Integrable (𝓕 (tracePair (tensor f g))) := by
    rw [tracePair_osc hf hg]
    exact (osc_cut hf hg hf' hg' one_pos).1
  have h := ht.fourierInv_fourier_eq h' hc
  rw [Real.fourierInv_eq,tracePair_osc hf hg] at h
  simpa using h

end Shock
