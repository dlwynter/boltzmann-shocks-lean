import Shock.TaperAngular

/-! Relative fourth-power loss controlled up to a product of normal pressure
and kinetic energy. The bound is independent of tangential first moments. -/
noncomputable section
open MeasureTheory Set HardSpheres
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child child_energy_le_total child_lipschitz sphereProbability)
namespace Shock.Taper

variable {v w : V} {L : ℝ}

lemma nearby (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2)
    (hr : 512 * ‖v-w‖ ≤ L) (hv : 16777216*|axial v| ≤ ‖v-w‖)
    (hw : 16777216*|axial w| ≤ ‖v-w‖) :
    2 * birth taper v w + ‖v-w‖^4/2048 ≤ ‖v-w‖ * (taper v + taper w) := by
  let μ := sphereProbability
  let F (n : S) := taper (child v w n)
  let A := 64 * L^2 * ‖v-w‖
  let B := ‖v‖^3 + ‖w‖^3 + 6*L^2*‖v-w‖
  let E := heightSet 0 (1/2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hi : Integrable F μ := taper_cubic.outgoing _ _ _
  have hm : MeasurableSet E := heightMeas _ _
  have hj := (integrable_const (μ := μ) A).indicator hm
  have ht : (∫ n, F n + A ∂μ) ≤ ∫ n, B + E.indicator (fun _ => A) n ∂μ := by
    apply integral_mono (hi.add (integrable_const _)) ((integrable_const _).add hj)
    intro n
    obtain ⟨ha,hb,_⟩ := speeds hl he
    obtain ⟨hp,h₁,h₂⟩ := child_bounds hl he n
    have hB : 2 * ‖child v w n‖^3 ≤ B := by
      unfold B
      linarith only [cube_near hp ha h₁,cube_near hp hb h₂]
    simp only [Pi.add_apply]
    by_cases hn : n ∈ E
    · rw [indicator_of_mem hn]
      exact add_le_add_left ((taper_le _).trans hB) _
    rw [indicator_of_notMem hn,add_zero]
    have hz : 1/2 ≤ |axial n| := by
      change ¬ |axial n - 0| ≤ 1/2 at hn
      rw [sub_zero] at hn
      exact le_of_not_ge hn
    exact (near_deficit hl he hr hv hw n hz).trans hB
  rw [integral_add hi (integrable_const _),integral_add (integrable_const _) hj,
    integral_indicator hm,setIntegral_const,smul_eq_mul,integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at ht
  have hprob : μ.real E ≤ 3/4 := by
    exact (height_probability 0 (by norm_num : (0:ℝ) ≤ 1/2)).trans (by norm_num)
  have hq := mul_le_mul_of_nonneg_right hprob hA
  have hp : ‖v-w‖^3 ≤ L^2*‖v-w‖ := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by
      linarith [norm_nonneg (v-w)] : ‖v-w‖ ≤ L) 2) (norm_nonneg _)
  have hc : 2 * (∫ n, F n ∂μ) + ‖v-w‖^3/2048 ≤ taper v + taper w := by
    simp only [A,B] at ht hq
    linarith only [ht,hq,horizontal he hv hw,hp,pow_nonneg (norm_nonneg (v-w)) 3]
  rw [taper_cubic.birth_eq taper_nonneg]
  change 2 * (‖v-w‖ * (∫ n, F n ∂μ)) + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hc (norm_nonneg (v-w))]

lemma sum_of_cubes {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ L)
    (he : L^2 = a^2+b^2) : 2*L^3 ≤ 3*(a^3+b^3) := by
  have hs (x : ℝ) (hx : 0 ≤ x) : 3*x^3 + 4/9*L^3 ≥ 3*L*x^2 := by
    linarith only [mul_nonneg (sq_nonneg (3*x-2*L)) (show 0 ≤ x+L/3 by positivity)]
  linarith only [hs a ha,hs b hb,congrArg (L * ·) he,pow_nonneg hl 3]

lemma far (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2) (hr : L ≤ 512 * ‖v-w‖)
    (hs : (7/8+1/64+1/64) * L^3 ≤ taper v + taper w) :
    2 * birth taper v w + ‖v-w‖^4/2048 ≤ ‖v-w‖ * (taper v + taper w) := by
  have hd := pow_le_pow_left₀ (norm_nonneg _) (speeds hl he).2.2 3
  linarith only [separated hl he hr,mul_le_mul_of_nonneg_left hs (norm_nonneg (v-w)),
    mul_le_mul_of_nonneg_right hd (norm_nonneg (v-w)),mul_nonneg (pow_nonneg hl 3) (norm_nonneg (v-w))]

lemma single (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2) (hv : ‖v‖ ≤ L/8) :
    L ≤ 512 * ‖v-w‖ ∧ (7/8+1/64+1/64) * L^3 ≤ taper v + taper w := by
  have hw : 31/32 * L ≤ ‖w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,he,sq_nonneg L]
  constructor
  · linarith [norm_sub_norm_le w v,norm_sub_rev v w]
  · unfold taper
    linarith only [pow_le_pow_left₀ (by positivity) hw 3,pow_nonneg hl 3,capGain_nonneg v,
      capGain_nonneg w,pow_nonneg (norm_nonneg v) 3]

def errorCoeff : ℝ := 2^76

lemma bad_direction (hl : 0 ≤ L) (hw : L/8 ≤ ‖w‖)
    (hz : ‖v-w‖ ≤ 16777216*|axial v|) :
    524301 * L^2 * ‖v-w‖^2 ≤ errorCoeff * (axial v ^ 2 * ‖w‖^2) := by
  have h₁ := pow_le_pow_left₀ (by positivity) hw 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow,sq_abs] at h₂
  unfold errorCoeff
  linarith only [mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _),
    mul_nonneg (sq_nonneg (axial v)) (sq_nonneg ‖w‖)]


/-- The relative fourth-power term survives all directions of the incoming pair. -/
theorem pair_bound (v w : V) :
    2 * birth taper v w + ‖v-w‖^4/2048 ≤
      ‖v-w‖ * (taper v + taper w) +
        errorCoeff * (axial v ^ 2 * ‖w‖^2 + axial w ^ 2 * ‖v‖^2) := by
  let L := Real.sqrt (‖v‖^2 + ‖w‖^2)
  have hl : 0 ≤ L := Real.sqrt_nonneg _
  have he : L^2 = ‖v‖^2 + ‖w‖^2 := Real.sq_sqrt (by positivity)
  have he' : L^2 = ‖w‖^2 + ‖v‖^2 := he.trans (add_comm _ _)
  have hC : 0 ≤ errorCoeff := by unfold errorCoeff; positivity
  have hpos : 0 ≤ errorCoeff * (axial v ^ 2 * ‖w‖^2 + axial w ^ 2 * ‖v‖^2) :=
    mul_nonneg hC (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rcases le_total ‖v‖ (L/8) with hv|hv
  · obtain ⟨ha,hb⟩ := single hl he hv
    exact (far hl he ha hb).trans (le_add_of_nonneg_right hpos)
  rcases le_total ‖w‖ (L/8) with hw|hw
  · obtain ⟨ha,hb⟩ := single hl he' hw
    rw [norm_sub_rev] at ha
    rw [add_comm (taper w)] at hb
    exact (far hl he ha hb).trans (le_add_of_nonneg_right hpos)
  have hd := (speeds hl he).2.2
  have hq : ‖v-w‖^4 ≤ 4*L^2*‖v-w‖^2 := by
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg ‖v-w‖)]
  have hp := mul_nonneg (sq_nonneg L) (sq_nonneg ‖v-w‖)
  rcases le_total (16777216 * |axial v|) ‖v-w‖ with hz|hz
  · rcases le_total (16777216 * |axial w|) ‖v-w‖ with ht|ht
    · apply le_trans _ (le_add_of_nonneg_right hpos)
      rcases le_total (512*‖v-w‖) L with hr|hr
      · exact nearby hl he hr hz ht
      apply far hl he hr
      linarith only [horizontal he hz ht,sum_of_cubes (norm_nonneg _) (norm_nonneg _) hl he,
        mul_le_mul_of_nonneg_left hd (sq_nonneg L),pow_nonneg hl 3]
    rw [norm_sub_rev] at ht
    have hx := bad_direction hl hv ht
    rw [norm_sub_rev] at hx
    linarith only [rough hl he,hq,hp,hx,
      mul_nonneg hC (mul_nonneg (sq_nonneg (axial v)) (sq_nonneg ‖w‖))]
  linarith only [rough hl he,hq,hp,bad_direction hl hw hz,
    mul_nonneg hC (mul_nonneg (sq_nonneg (axial w)) (sq_nonneg ‖v‖))]

end Shock.Taper
