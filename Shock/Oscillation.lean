import Shock.Plancherel
/-! The scalar Fourier bound in three velocity dimensions. The inputs
are centered at the output velocity and may be complex-valued. -/
noncomputable section
open MeasureTheory Filter Set HardSpheres
open scoped RealInnerProductSpace FourierTransform ENNReal
namespace Shock

def wave (t : ℝ) (p q : V) : ℂ := Real.fourierChar (t * ⟪p,q⟫)
@[simp] theorem wave_norm (t p q) : ‖wave t p q‖ = 1 := Circle.norm_coe _

def innerWave (g : V → ℂ) (t : ℝ) (p : V) := ∫ q, wave t p q * g q
def osc (f g : V → ℂ) (t : ℝ) := ∫ p, f p * innerWave g t p
def oneNorm (g : V → ℂ) := ∫ p, ‖g p‖
def twoNorm (g : V → ℂ) := Real.sqrt (∫ p, ‖g p‖ ^ 2)

theorem innerWave_eq (g t p) : innerWave g t p = 𝓕 g (-t • p) := by
  rw [innerWave,Real.fourier_eq]
  simp only [wave,real_inner_smul_right,real_inner_comm p,neg_mul,neg_neg,Circle.smul_def,smul_eq_mul]

variable {f g : V → ℂ} {t : ℝ}

theorem innerWave_integrable (hg : Integrable g) (t p) :
    Integrable (fun q => wave t p q * g q) := by
  have hc : Continuous (wave t p) := by unfold wave; fun_prop
  apply hg.norm.mono' (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [] with q
  simp

theorem innerWave_bound (g t p) : ‖innerWave g t p‖ ≤ oneNorm g := by
  simpa [oneNorm,innerWave,norm_mul] using norm_integral_le_integral_norm
    (fun q => wave t p q * g q) (μ := volume)

theorem innerWave_continuous (hg : Integrable g) :
    Continuous (fun z : ℝ × V => innerWave g z.1 z.2) := by
  simp_rw [innerWave_eq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg).comp
    (by fun_prop : Continuous (fun z : ℝ × V => -z.1 • z.2))

theorem osc_integrable (hf : Integrable f) (hg : Integrable g) (t) :
    Integrable (fun p => f p * innerWave g t p) := by
  apply (hf.norm.mul_const (oneNorm g)).mono'
    (hf.aestronglyMeasurable.mul ((innerWave_continuous hg).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  filter_upwards [] with p
  change ‖f p * innerWave g t p‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (innerWave_bound _ _ _) (norm_nonneg _)

theorem osc_one (hf : Integrable f) (g t) : ‖osc f g t‖ ≤ oneNorm f * oneNorm g := by
  unfold osc
  rw [oneNorm,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
  filter_upwards [] with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (innerWave_bound _ _ _) (norm_nonneg _)

theorem cs_complex (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ p, f p * g p‖ ≤ twoNorm f * twoNorm g := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun p => ‖f p‖) (g := fun p => ‖g p‖)
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  apply (norm_integral_le_integral_norm _).trans
  simpa [twoNorm,Real.sqrt_eq_rpow,norm_mul] using h

theorem innerWave_two (hg : Integrable g) (h₂ : MemLp g 2 volume) (ht : t ≠ 0) :
    MemLp (innerWave g t) 2 volume ∧
    twoNorm (innerWave g t) = |t| ^ (-(3/2:ℝ)) * twoNorm g := by
  have hi := fourier_integral_memLp hg h₂
  have hm : Continuous (innerWave g t) :=
    (innerWave_continuous hg).comp (continuous_const.prodMk continuous_id)
  constructor
  · rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simp_rw [innerWave_eq]
    exact ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).comp_smul (neg_ne_zero.mpr ht)
  unfold twoNorm
  simp_rw [innerWave_eq]
  rw [Measure.integral_comp_smul volume (fun q => ‖𝓕 g q‖^2),fourier_integral_norm_sq hg h₂,
    finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,abs_inv,abs_pow,abs_neg,Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_inv, Real.sqrt_eq_rpow,Real.rpow_neg (abs_nonneg _),
    show (3/2:ℝ) = (↑(3:ℕ)) * (1/2:ℝ) by norm_num,Real.rpow_natCast_mul (abs_nonneg _)]

theorem osc_two (hf : MemLp f 2 volume) (hg : Integrable g) (h₂ : MemLp g 2 volume)
    (ht : t ≠ 0) :
    ‖osc f g t‖ ≤ |t| ^ (-(3/2:ℝ)) * (twoNorm f * twoNorm g) := by
  obtain ⟨hi,he⟩ := innerWave_two hg h₂ ht
  exact (cs_complex hf hi).trans_eq (by rw [he]; ring)

theorem fourier_bound (hf : Integrable f) (hg : Integrable g)
    (hf' : MemLp f 2 volume) (hg' : MemLp g 2 volume) (ht : t ≠ 0) :
    ‖osc f g t‖ ≤ min (oneNorm f * oneNorm g) (|t| ^ (-(3/2:ℝ)) * (twoNorm f * twoNorm g)) :=
  le_min (osc_one hf g t) (osc_two hf' hg hg' ht)

end Shock
