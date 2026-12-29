import Shock.Recovery
import Shock.SecondLaw

/-! Entropy budget for signed lower tests, allowing pointwise
infinite dissipation. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

open OAI.BoltzmannNonuniqueness.CollisionCompactness

theorem positive_integral {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  refine (ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part (fun x => le_max_left _ _))).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (Eventually.of_forall fun _ => le_max_right _ _)]
  simp [ENNReal.ofReal_max]

variable {m B C a b : ℝ} {F : Path} {g : Y}

theorem Profile.spend (hf : Profile m F) (hc : Budget m B) (hab : a ≤ b) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume a b)
    (hp : ∀ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal C * Shock.dissipation (F x)) :
    (∫ x in a..b, f x) ≤ C*B := by
  have hb : 0 ≤ B := zero_le_one.trans hc.one
  rcases hab.eq_or_lt with rfl|hab
  · simpa using mul_nonneg hC hb
  rw [intervalIntegral.integral_of_le hab.le,← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hb),
    ENNReal.ofReal_mul hC]
  refine (positive_integral ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi)).trans
    ((lintegral_mono hp).trans ?_)
  rw [lintegral_const_mul _ (measurable_dissipation F)]
  apply mul_le_mul_right
  refine (lintegral_mono_set Ioc_subset_Icc_self).trans
    (((hf.toEquation.entropy hf.nonneg) a b hab).2.trans (ENNReal.ofReal_le_ofReal ?_))
  linarith only [(hf.entropy_bounds a).2,(hf.entropy_bounds b).1,hc.entropy]

def incoming (g : Y) (z : CollisionSpace) :=
  preRate (extendV (phys g)) z / (2*Real.pi)
def outgoingRate (g : Y) (z : CollisionSpace) :=
  postRate (extendV (phys g)) z / (2*Real.pi)

theorem incoming_int (g : Y) : Integrable (incoming g) collisionVol := by
  have hm : Measurable (extendV (phys g)) := (phys_continuous g).measurable.comp measurable_snd
  have hi := invariant_mass.toCubic.test_rate (preRate_measurable hm) (pairWeight_pre g)
  apply (hi.div_const (2*Real.pi)).congr
  filter_upwards [] with z
  simp only [testRate,extendV,one_mul]; rfl

theorem outgoing_int (g : Y) : Integrable (outgoingRate g) collisionVol :=
  (scatterTriple_measurePreserving (volume : Measure X)).integrable_comp_of_integrable (incoming_int g)

theorem incoming_eq (g : Y) : (∫ z, incoming g z ∂collisionVol) = lossTest (radial 0) g := by
  have hi := angular_marginal
    (H := fun v w n => collisionKernel v w n * phys g v * phys g w / (2*Real.pi)) (incoming_int g)
  rw [(radial_cubic (by decide : 0 ≤ 3)).death g |>.2]
  refine hi.2.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  dsimp only
  rw [integral_div,integral_mul_const,integral_mul_const,integral_collisionKernel_sphereArea]
  simp only [tensorTest,death,radial,pow_zero,one_mul]
  field_simp

theorem outgoing_eq (g : Y) : (∫ z, outgoingRate g z ∂collisionVol) =
    ∫ z, incoming g z ∂collisionVol :=
  (scatterTriple_measurePreserving (volume : Measure X)).integral_comp
    scatterTripleEquiv.measurableEmbedding (incoming g)

theorem entropy_test (hg : Positive g) {J : CollisionSpace → ℝ}
    (hC : 0 ≤ C) (hi : Integrable J collisionVol)
    (hp : ∀ z, J z ≤ C * entropyJump g z) :
    ENNReal.ofReal (∫ z, J z ∂collisionVol) ≤ ENNReal.ofReal C * Shock.dissipation g := by
  rw [dissipation_space,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (positive_integral hi).trans (lintegral_mono fun z => ?_)
  dsimp only
  rw [← (entropyJump_eq hg z).2,← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hp z)

theorem rates (hg : Positive g) (z : CollisionSpace) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ r ∧ incoming g z = r*a ∧ outgoingRate g z = r*b ∧
      entropyJump g z = r/4 * ((a-b)*(Real.log a-Real.log b)) := by
  rcases z with ⟨⟨x,v,w⟩,n⟩
  let a := phys g v * phys g w
  let b := phys g (scatterLeft v w n) * phys g (scatterRight v w n)
  have ha : 0 < a := mul_pos (hg _) (hg _)
  have hb : 0 < b := mul_pos (hg _) (hg _)
  refine ⟨a,b,rate v (w,n),ha,hb,rate_nonneg _ _,?_,?_,?_⟩
  · unfold incoming rate preRate extendV a; dsimp; ring
  · rw [outgoingRate,postRate_formula]
    unfold rate extendV b; dsimp; ring
  have hx := collisionJump_log_density (extendV (phys g)) (fun p => hg _) ((x,v,w),n)
  unfold entropyJump
  change collisionJump (fun p => Real.log (extendV (phys g) p)) _ * _ / _ = _
  rw [hx]
  change Real.log (b/a) * _ / _ = _
  rw [Real.log_div hb.ne' ha.ne',postRate_formula]
  unfold rate preRate extendV b a; dsimp; ring
end Shock
