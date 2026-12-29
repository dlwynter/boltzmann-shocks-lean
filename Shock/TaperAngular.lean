import Shock.Povzner
import Shock.Taper

/-! Quantitative angular bounds for the tapered cubic test. -/
noncomputable section
open MeasureTheory Set HardSpheres
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child child_energy_le_total child_lipschitz sphereProbability)
namespace Shock.Taper

variable {v w : V} {L : ℝ}

lemma speeds (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2) :
    ‖v‖ ≤ L ∧ ‖w‖ ≤ L ∧ ‖v-w‖ ≤ 2*L := by
  have a : ‖v‖ ≤ L := le_of_sq_le_sq (by linarith [sq_nonneg ‖w‖]) hl
  have b : ‖w‖ ≤ L := le_of_sq_le_sq (by linarith [sq_nonneg ‖v‖]) hl
  exact ⟨a,b,by linarith [norm_sub_le v w]⟩

lemma child_bounds (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2) (n : S) :
    ‖child v w n‖ ≤ L ∧ ‖child v w n-v‖ ≤ ‖v-w‖ ∧ ‖child v w n-w‖ ≤ ‖v-w‖ := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hc (p : V) : child p p n = p := by
    simp only [child,sub_self,norm_zero,zero_div,zero_smul,add_zero]
    module
  refine ⟨le_of_sq_le_sq ((child_energy_le_total v w n hn).trans_eq he.symm) hl,?_,?_⟩
  · simpa only [hc,sub_self,norm_zero,zero_add,norm_sub_rev w v] using
      child_lipschitz v w v v n hn
  · simpa only [hc,sub_self,norm_zero,add_zero] using child_lipschitz v w w w n hn

lemma rough (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2) :
    2 * birth taper v w ≤ ‖v-w‖ * (taper v + taper w + 524300 * L^2 * ‖v-w‖) := by
  let μ := sphereProbability
  let F (n : S) := taper (child v w n)
  let C := taper v + taper w + 524300 * L^2 * ‖v-w‖
  have hi : Integrable F μ := taper_cubic.outgoing _ _ _
  have hm : (∫ n, 2 * F n ∂μ) ≤ ∫ _ : S, C ∂μ := by
    apply integral_mono (hi.const_mul _) (integrable_const _)
    intro n
    obtain ⟨ha,hb,_⟩ := speeds hl he
    obtain ⟨hp,hv,hw⟩ := child_bounds hl he n
    unfold F C
    linarith only [lip hp ha hv,lip hp hb hw]
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at hm
  rw [taper_cubic.birth_eq taper_nonneg,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)

lemma separated (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2) (hr : L ≤ 512 * ‖v-w‖) :
    2 * birth taper v w ≤ (7/8+1/64) * L^3 * ‖v-w‖ := by
  have heq : birth taper v w = birth (radial 3) v w + birth capGain v w := by
    rw [taper_cubic.birth_eq taper_nonneg,(radial_cubic le_rfl).birth_eq (radial_nn _),
      capGain_cubic.birth_eq capGain_nonneg,← mul_add,← integral_add
        ((radial_cubic le_rfl).outgoing v w _) (capGain_cubic.outgoing v w _)]
    rfl
  have hc : birth capGain v w ≤ 3*(L/262144)*L^3 := by
    apply capGain_cubic.slab capGain_nonneg _ _ (by positivity) (by positivity)
    intro p hp hn
    have hu := le_of_sq_le_sq (hp.trans_eq he.symm) hl
    refine ⟨?_,(capGain_le p).trans (pow_le_pow_left₀ (norm_nonneg _) hu 3)⟩
    by_contra! h
    have hz : ‖p‖ - 262144 * |axial p| ≤ 0 := by linarith
    exact hn (by rw [capGain,max_eq_right hz,mul_zero])
  have hn : 0 ≤ L^3 * ‖v-w‖ := by positivity
  linarith only [heq,radial_birth_energy v w hl he,hc,
    mul_le_mul_of_nonneg_right hr (pow_nonneg hl 3),hn]

lemma cap_deficit {p : V} {r : ℝ} (hr : 0 ≤ r) (hp : 256*r ≤ ‖p‖)
    (hL : L^2/4 ≤ ‖p‖^2) (hz : r/8 ≤ |axial p|) :
    taper p + 64 * L^2*r ≤ 2 * ‖p‖^3 := by
  have ht : max (‖p‖-262144*|axial p|) 0 ≤ ‖p‖-256*r := by
    apply max_le <;> linarith
  unfold taper capGain
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ‖p‖),
    mul_le_mul_of_nonneg_right hL hr]

lemma near_deficit (hl : 0 ≤ L) (he : L^2 = ‖v‖^2+‖w‖^2)
    (hr : 512 * ‖v-w‖ ≤ L) (hv : 16777216*|axial v| ≤ ‖v-w‖)
    (hw : 16777216*|axial w| ≤ ‖v-w‖) (n : S) (hn : 1/2 ≤ |axial n|) :
    taper (child v w n) + 64 * L^2 * ‖v-w‖ ≤ 2 * ‖child v w n‖^3 := by
  let p := child v w n
  obtain ⟨_,ha,hb⟩ := child_bounds hl he n
  have h0 := norm_nonneg (v-w)
  have hp : L/2 ≤ ‖p‖ := by
    have h1 : ‖v‖ ≤ ‖p‖ + ‖v-w‖ :=
      sub_le_iff_le_add'.mp ((norm_sub_norm_le v p).trans ((norm_sub_rev v p).le.trans ha))
    have h2 : ‖w‖ ≤ ‖p‖ + ‖v-w‖ :=
      sub_le_iff_le_add'.mp ((norm_sub_norm_le w p).trans ((norm_sub_rev w p).le.trans hb))
    by_contra! lt
    have h3 : ‖v‖ ≤ 3*L/5 := by linarith
    have h4 : ‖w‖ ≤ 3*L/5 := by linarith
    have hl' : 0 < L := by linarith [norm_nonneg p]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h3 2,pow_le_pow_left₀ (norm_nonneg _) h4 2,
      he,pow_pos hl' 2]
  refine cap_deficit h0 (by change _ ≤ ‖p‖; linarith)
    (by linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ L/2) hp 2]) ?_
  change ‖v-w‖/8 ≤ |1/2*(axial v+axial w) + ‖v-w‖/2*axial n|
  have hx := abs_add_le (axial v) (axial w)
  have hy := abs_sub_abs_le_abs_sub (‖v-w‖/2*axial n) (-(1/2*(axial v+axial w)))
  rw [sub_neg_eq_add,add_comm (‖v-w‖/2*axial n),abs_neg,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v-w‖/2),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hy
  linarith only [hv,hw,hx,hy,mul_le_mul_of_nonneg_left hn h0,h0]

end Shock.Taper
