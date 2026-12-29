import Shock.Regularize

noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open scoped ENNReal
namespace Shock

variable {F : Path} {e a b : ℝ}

def testIntegral (e : ℝ) (F G : Path) (a b : ℝ) :=
  ∫ p, logTest e F G p ∂((volume.restrict (Icc a b)).prod volume)

theorem Equation.log_along (hq : Equation F) (hn : Nonnegative F) (he : 0 < e)
    (hab : a ≤ b) (v : V) :
    (∫ x in Icc a b, logTest e F F (x,v)) =
      entropyIntegrand (reg e (F b)) v - entropyIntegrand (reg e (F a)) v := by
  by_cases hv : axial v = 0
  · simp [logTest,hq.grazing _ v hv,entropyIntegrand,hv]
  let r (x) := phys (reg e (F x)) v
  let H (x) := axial v * (r x * Real.log (r x) - r x)
  have hr (x) : 0 < r x := reg_pos he hn x v
  have hd (x : ℝ) : HasDerivAt H (logTest e F F (x,v)) x := by
    have hu : HasDerivAt r (velocityQ (phys (F x)) v / axial v) x := by
      unfold r
      simp_rw [phys_reg]
      exact (hq.deriv x v hv).add_const _
    convert (((hu.mul (hu.log (hr x).ne')).sub hu).const_mul (axial v)) using 1
    change Real.log (r x) * velocityQ (phys (F x)) v = _
    have hx := (hr x).ne'
    field_simp
    ring
  have hc : Continuous (fun x => logTest e F F (x,v)) :=
    ((continuous_logReg he hn).comp (continuous_id.prodMk continuous_const)).mul
      ((continuous_Q v).comp F.continuous)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b)

theorem Equation.log_balance (hq : Equation F) (hn : Nonnegative F) (he : 0 < e)
    (hab : a ≤ b) : testIntegral e F F a b =
      entropyFlux (reg e (F b)) - entropyFlux (reg e (F a)) := by
  have hh (g) : entropyFlux g = ∫ v, entropyIntegrand g v := rfl
  rw [testIntegral,integral_prod_symm _ (logTest_on he hn F a b),hh,hh,
    ← integral_sub (integrable_entropyFlux _) (integrable_entropyFlux _)]
  exact integral_congr_ae (Eventually.of_forall (hq.log_along hn he hab))

theorem testIntegral_expand (hn : Nonnegative F) (he : 0 < e) (a b : ℝ) :
    testIntegral e F (lifted e F) a b =
      testIntegral e F F a b + e * (testIntegral e F (lifted 1 F) a b - testIntegral e F F a b) := by
  have hi := logTest_on he hn F a b
  have hj := logTest_on he hn (lifted 1 F) a b
  have hk : Integrable (fun p => e * (logTest e F (lifted 1 F) p - logTest e F F p))
      ((volume.restrict (Icc a b)).prod volume) := (hj.sub hi).const_mul e
  rw [testIntegral,testIntegral,testIntegral,← integral_sub hj hi,← integral_const_mul,
    ← integral_add hi hk]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [logTest,lifted_apply]
  rw [Q_reg e]
  ring

theorem testIntegral_zero (hn : Nonnegative F) (G : Path) (a b : ℝ)
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ε n * testIntegral (ε n) F G a b) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => ε n * logBound F (ε n)) atTop (𝓝 0) := by
    have ha := ((Real.continuous_mul_log.tendsto 0).comp ht).abs
    simp only [Function.comp_def,zero_mul,abs_zero,abs_mul,abs_of_pos (he _)] at ha
    have hb := (ht.mul (tendsto_const_nhds (x := ‖F‖) |>.add
      (ht.mul_const ‖seed‖))).add ha |>.add ht
    simpa only [logBound,mul_add,mul_one,zero_mul,zero_add,add_zero] using hb
  let μ := volume.restrict (Icc a b)
  have hB (n) : ‖testIntegral (ε n) F G a b‖ ≤
      μ.real univ * (2*logBound F (ε n)*qBound ‖G‖ * velocityMass) := by
    have hi := (((integrable_inv_E_pow 2 le_rfl).const_mul
      (2*logBound F (ε n)*qBound ‖G‖)).comp_snd μ)
    refine (norm_integral_le_of_norm_le (f := logTest (ε n) F G) hi
      (Eventually.of_forall fun p => (logReg_cubic (he n) hn p.1).Q_majorant G p.1 p.2)).trans_eq ?_
    rw [integral_fun_snd (fun v => 2*logBound F (ε n)*qBound ‖G‖ * (E v ^ 2)⁻¹),integral_const_mul,smul_eq_mul]
    rfl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := hl.mul_const (μ.real univ * (2*qBound ‖G‖ * velocityMass))
  rw [zero_mul] at hlim
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (he n)]
  linarith only [mul_le_mul_of_nonneg_left (hB n) (he n).le]

theorem testIntegral_prod (hn : Nonnegative F) (he : 0 < e) (a b : ℝ) :
    0 ≤ -testIntegral e F (lifted e F) a b ∧
    (∫⁻ x in Icc a b, Shock.dissipation (reg e (F x))) =
      ENNReal.ofReal (-testIntegral e F (lifted e F) a b) := by
  have hi := logTest_on he hn (lifted e F) a b
  have hp (x) := dissipation_eq (reg_pos he hn x) (logReg_cubic he hn x)
  have hh (x) : 0 ≤ -(∫ v, logTest e F (lifted e F) (x,v)) := (hp x).1
  rw [testIntegral,integral_prod _ hi,← integral_neg]
  refine ⟨integral_nonneg hh,?_⟩
  have hk : IntegrableOn (fun x => -(∫ v, logTest e F (lifted e F) (x,v))) (Icc a b) := hi.integral_prod_left.neg
  rw [ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall hh)]
  exact lintegral_congr fun x => (hp x).2

end Shock
