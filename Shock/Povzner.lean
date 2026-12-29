import Shock.Outgoing

/-! A chord estimate for the third moment. Only the first absolute
angular moment is needed. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child child_energy child_pair_energy
  child_energy_le_total sphereProbability sphereProbability_neg sphere_abs_inner_integral
  sphere_abs_inner_integrable energyRadius_le)

def radial (k : ℕ) (v : V) := ‖v‖ ^ k
theorem radial_nn (k : ℕ) (v : V) : 0 ≤ radial k v := by unfold radial; positivity

theorem radial_cubic {k : ℕ} (hk : k ≤ 3) : Cubic (radial k) 1 := by
  refine ⟨by unfold radial; fun_prop,zero_le_one,fun v => ?_⟩
  rw [abs_of_nonneg (radial_nn _ _),one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) k).trans
    ((pow_le_pow_right₀ (one_le_bracket v) hk).trans_eq ?_)
  rw [pow_succ, bracket_sq]

private theorem chord {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ L)
    (he : a^2+b^2 = L^2) :
    a^3+b^3 ≤ L * (3/4*L^2 + 1/4*|a^2-b^2|) := by
  rcases hl.eq_or_lt with h|h
  · have h₁ : a = 0 := by nlinarith
    have h₂ : b = 0 := by nlinarith
    simp [h₁,h₂,h.symm]
  apply le_of_mul_le_mul_left _ h
  have hd : |a^2-b^2| ≤ L^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have he' : (a^2+b^2)^2 = (L^2)^2 := congrArg (·^2) he
  have hm := mul_le_mul_of_nonneg_left hd (abs_nonneg (a^2-b^2))
  rw [← sq,sq_abs] at hm
  linarith only [sq_nonneg (a*(L-a)),sq_nonneg (b*(L-b)),hm,he',
    congrArg (L^2 * ·) he]

private theorem cross {r b L d : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (_hl : 0 ≤ L)
    (he : L^2 = r^2+b^2) (hd : 0 ≤ d) (ht : d ≤ r+b) :
    d*L^3 ≤ d*(r^3+b^3) + 2*r^2*b^2 := by
  have hs : (r+b)*L ≤ L^2+r*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he]
    nlinarith only [sq_nonneg (r*b)]
  rcases le_total (L^3) (r^3+b^3) with h|h
  · exact (mul_le_mul_of_nonneg_left h hd).trans (le_add_of_nonneg_right (by positivity))
  have hx := mul_le_mul_of_nonneg_left hs (sq_nonneg L)
  rw [he] at hx
  have hy := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)
  linarith only [hx,hy,congrArg ((r+b)*L * ·) he]

theorem radial_birth_energy (v w : V) {L : ℝ} (hl : 0 ≤ L)
    (he : L^2 = ‖v‖^2+‖w‖^2) :
    birth (radial 3) v w ≤ ‖v-w‖ * (7/16*L^3) := by
  let f (n : S) := radial 3 (child v w n)
  let μ := sphereProbability
  let g (n : S) := |⟪v+w, (n : V)⟫|
  have hi : Integrable f μ := (radial_cubic le_rfl).outgoing _ _ _
  have hm : MeasurePreserving (Neg.neg : S → S) μ μ := ⟨by fun_prop,sphereProbability_neg⟩
  have hi' := hm.integrable_comp_of_integrable hi
  have hneg : (∫ n, (f ∘ Neg.neg) n ∂μ) = ∫ n, f n ∂μ := by
    have hx := integral_map (φ := Neg.neg) (μ := μ) (f := f) hm.measurable.aemeasurable
      (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
    rw [hm.map_eq] at hx
    exact hx.symm
  have hj : Integrable g μ := sphere_abs_inner_integrable _
  have hp : (∫ n, f n + (f ∘ Neg.neg) n ∂μ) ≤
      ∫ n, L * (3/4*L^2 + (1/4*‖v-w‖)*g n) ∂μ := by
    apply integral_mono (hi.add hi') (((integrable_const _).add (hj.const_mul _)).const_mul _)
    intro n
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hx := chord (norm_nonneg _) (norm_nonneg _) hl ((child_pair_energy v w n hn).trans he.symm)
    have hh : ‖child v w n‖^2 - ‖child v w (-(n:V))‖^2 = ‖v-w‖ * ⟪v+w,(n:V)⟫ := by
      rw [child_energy v w n hn,child_energy v w (-(n:V)) (by simp [hn]),inner_neg_right]
      ring
    rw [hh,abs_mul,abs_of_nonneg (norm_nonneg _),← mul_assoc (1/4:ℝ)] at hx
    exact hx
  rw [integral_add hi hi',hneg,integral_const_mul,integral_add (integrable_const _)
    (hj.const_mul _),integral_const_mul,integral_const] at hp
  have hg : (∫ n, g n ∂μ) = ‖v+w‖/2 := sphere_abs_inner_integral _
  rw [integral_const_mul,hg,probReal_univ,one_smul] at hp
  have h₁ : (∫ n, f n ∂μ) ≤ 7/16*L^3 := by
    have hx : ‖v-w‖*‖v+w‖ ≤ L^2 := (energyRadius_le _ _).trans_eq he.symm
    linarith only [hp,mul_le_mul_of_nonneg_left hx hl]
  rw [(radial_cubic le_rfl).birth_eq (radial_nn _)]
  exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg (v-w))

theorem radial_birth (v w : V) :
    birth (radial 3) v w ≤ 7/16 * ((‖v‖^3+‖w‖^3)*‖v-w‖ + 2*‖v‖^2*‖w‖^2) := by
  let L := Real.sqrt (‖v‖^2+‖w‖^2)
  have hl : 0 ≤ L := Real.sqrt_nonneg _
  have he : L^2 = ‖v‖^2+‖w‖^2 := Real.sq_sqrt (by positivity)
  refine (radial_birth_energy v w hl he).trans ?_
  linarith only [cross (norm_nonneg _) (norm_nonneg _) hl he (norm_nonneg _) (norm_sub_le v w)]
end Shock
