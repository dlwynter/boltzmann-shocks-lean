import Shock.Dissipation

/-! Full (non-cutoff) entropy production at strictly positive slices. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness OAI.BoltzmannNonuniqueness.CollisionCompactness
open scoped ENNReal
namespace Shock

theorem relative_positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    relativeCost a b = ENNReal.ofReal ((b-a)*(Real.log b - Real.log a)) ∧
    0 ≤ (b-a)*(Real.log b - Real.log a) := by
  constructor
  · by_cases h : a = b
    · simp [h,relativeCost]
    rw [relativeCost,ite_eq_right h,ite_eq_right (mul_pos ha hb).ne',Real.log_div ha.ne' hb.ne']
    congr 1
    ring
  rcases le_total a b with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log ha h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.log_le_log hb h))

def prodSpace (g : Y) (z : CollisionSpace) := production g z.1.2.1 (z.1.2.2,z.2)

theorem dissipation_space (g : Y) :
    Shock.dissipation g = ∫⁻ z, prodSpace g z ∂collisionVol := by
  let p (q : V × V) (n : S) := production g q.1 (q.2,n)
  have hm : Measurable (Function.uncurry p) := production_meas continuous_const
    (continuous_fst.comp continuous_fst) ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hb : Measurable (fun q => ∫⁻ n, p q n ∂sphereArea) :=
    Measurable.lintegral_prod_right hm
  have h : Measurable (prodSpace g) := production_meas continuous_const
    (by fun_prop) (by fun_prop)
  rw [collisionVol,lintegral_prod _ h.aemeasurable]
  change _ = ∫⁻ q : X × V × V, (∫⁻ n, p q.2 n ∂sphereArea) ∂(volume.prod volume)
  rw [lintegral_prod (fun q : X × V × V => ∫⁻ n, p q.2 n ∂sphereArea) (hb.comp measurable_snd).aemeasurable]
  dsimp only
  rw [lintegral_const]
  simp
  rw [Measure.volume_eq_prod,lintegral_prod _ hb.aemeasurable]
  apply lintegral_congr
  intro v
  exact lintegral_prod (production g v)
    (production_meas continuous_const continuous_const continuous_id).aemeasurable

def entropyJump (g : Y) (z : CollisionSpace) :=
  collisionJump (extendV (fun v => Real.log (phys g v))) z *
    (postRate (extendV (phys g)) z - preRate (extendV (phys g)) z) / (8*Real.pi)

theorem entropyJump_eq {g : Y} (hg : Positive g) (z) :
    0 ≤ entropyJump g z ∧ ENNReal.ofReal (entropyJump g z) = prodSpace g z := by
  rcases z with ⟨⟨x,v,w⟩,n⟩
  let a := phys g v * phys g w
  let b := phys g (scatterLeft v w n) * phys g (scatterRight v w n)
  have ha : 0 < a := mul_pos (hg _) (hg _)
  have hb : 0 < b := mul_pos (hg _) (hg _)
  have he : entropyJump g ((x,v,w),n) = rate v (w,n) / 4 * ((b-a)*(Real.log b - Real.log a)) := by
    have hx := collisionJump_log_density (extendV (phys g)) (fun p => hg _) ((x,v,w),n)
    unfold entropyJump
    change collisionJump (fun p => Real.log (extendV (phys g) p)) _ * _ / _ = _
    rw [hx]
    change Real.log (b/a) * _ / _ = _
    rw [Real.log_div hb.ne' ha.ne']
    rw [postRate_formula]
    unfold rate preRate extendV b a
    dsimp
    ring
  have hr := div_nonneg (rate_nonneg v (w,n)) (by norm_num : (0:ℝ) ≤ 4)
  rw [he,ENNReal.ofReal_mul hr]
  exact ⟨mul_nonneg hr (relative_positive ha hb).2,
    congrArg (_ * ·) (relative_positive ha hb).1.symm⟩

theorem entropyJump_integral {g : Y} {C : ℝ} (h : Cubic (fun v => Real.log (phys g v)) C) :
    Integrable (entropyJump g) collisionVol ∧
      (∫ z, entropyJump g z ∂collisionVol) = -(∫ v, Real.log (phys g v) * velocityQ (phys g) v) := by
  let ψ := extendV (fun v => Real.log (phys g v))
  let f := extendV (phys g)
  let A (z : CollisionSpace) := collisionJump ψ z * preRate f z
  let B (z : CollisionSpace) := collisionJump ψ z * postRate f z
  have hi : Integrable A collisionVol := h.jump_integrable g
  have H := scatterTriple_measurePreserving (volume : Measure X)
  have he : A ∘ scatterTriple = -B := by
    ext z
    simp only [Function.comp_apply,A,B,collisionJump_scatter,preRate_scatter_full,Pi.neg_apply,neg_mul]
  have hj : Integrable B collisionVol := by
    have ht := H.integrable_comp_of_integrable hi
    rw [he] at ht
    simpa only [neg_neg,collisionVol] using ht.neg
  have hx : (∫ z, B z ∂collisionVol) = -(∫ z, A z ∂collisionVol) := by
    have ht := H.integral_comp scatterTripleEquiv.measurableEmbedding A
    simp only [A,collisionJump_scatter,preRate_scatter_full,neg_mul,integral_neg] at ht
    exact neg_eq_iff_eq_neg.mp ht
  have heq : entropyJump g = (fun z => (B z - A z)/(8*Real.pi)) := by
    ext z
    rw [entropyJump,mul_sub]
  rw [heq]
  refine ⟨(hj.sub hi).div_const _,?_⟩
  rw [integral_div,integral_sub hj hi,hx,h.weak]
  unfold A ψ f
  ring

theorem dissipation_eq {g : Y} {C : ℝ} (hg : Positive g)
    (h : Cubic (fun v => Real.log (phys g v)) C) :
    0 ≤ -(∫ v, Real.log (phys g v) * velocityQ (phys g) v) ∧
    Shock.dissipation g = ENNReal.ofReal (-(∫ v, Real.log (phys g v) * velocityQ (phys g) v)) := by
  obtain ⟨hi,he⟩ := entropyJump_integral h
  rw [← he,dissipation_space,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => (entropyJump_eq hg z).1)]
  exact ⟨integral_nonneg (fun z => (entropyJump_eq hg z).1),
    lintegral_congr fun z => (entropyJump_eq hg z).2.symm⟩

end Shock
