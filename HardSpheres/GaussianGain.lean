import HardSpheres.HighVelocity

/-! Gaussian barrier for the positive linearized operator. After swapping
the children, the impact weight is the displacement of the right child. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace HardSpheres
open scoped ENNReal

def childTest (g h : V → ℝ) (v : V) (l : Bool) (p : V × S) :=
  gainTerm g v p * h (if l then (childPair v p).1 else (childPair v p).2)

theorem integrable_childTest {M B : ℝ} (hM : 0 ≤ M) {g h : V → ℝ}
    (hm : Measurable g) (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M)
    (hn : Measurable h) (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ B)
    (v : V) (l : Bool) : Integrable (childTest g h v l) pairVol := by
  have hc : Measurable (fun p => h (if l then (childPair v p).1 else (childPair v p).2)) := by
    cases l
    · exact hn.comp (measurable_snd.comp (measurable_childPair v))
    exact hn.comp (measurable_fst.comp (measurable_childPair v))
  have ht := (integrable_gainTerm hM hm hg v).mul_const B
  apply ht.mono' ((measurable_gainTerm hm v).mul hc).aestronglyMeasurable
  filter_upwards [] with p
  have hp := gainTerm_nonneg (fun w => (hg w).1) v p
  have hu (w : V) : h w ≤ B := (le_mul_of_one_le_left (hh w).1 (one_le_W w)).trans (hh w).2
  change ‖childTest g h v l p‖ ≤ gainTerm g v p * B
  rw [childTest,Real.norm_of_nonneg (mul_nonneg hp (hh _).1)]
  exact mul_le_mul_of_nonneg_left (hu _) hp

theorem childTest_swap {M B : ℝ} (hM : 0 ≤ M) {g h : V → ℝ}
    (hm : Measurable g) (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M)
    (hn : Measurable h) (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ B) (v : V) :
    (∫ p, childTest g h v true p ∂pairVol) = ∫ p, childTest g h v false p ∂pairVol := by
  have ht (l : Bool) : ENNReal.ofReal (∫ p, childTest g h v l p ∂pairVol) =
      ∫⁻ q, ENNReal.ofReal (h (if l then q.1 else q.2)) ∂gainLaw g v := by
    have hj : Measurable (fun q : V × V => ENNReal.ofReal (h (if l then q.1 else q.2))) := by
      cases l
      · exact ENNReal.measurable_ofReal.comp (hn.comp measurable_snd)
      exact ENNReal.measurable_ofReal.comp (hn.comp measurable_fst)
    have hp (p : V × S) := gainTerm_nonneg (fun w => (hg w).1) v p
    rw [gainLaw_lintegral hm v hj,ofReal_integral_eq_lintegral_ofReal
      (integrable_childTest hM hm hg hn hh v l)
      (Filter.Eventually.of_forall fun p => mul_nonneg (hp p) (hh _).1)]
    apply lintegral_congr
    intro p
    exact ENNReal.ofReal_mul (hp p)
  have hpos (l : Bool) : 0 ≤ ∫ p, childTest g h v l p ∂pairVol :=
    integral_nonneg fun p => mul_nonneg (gainTerm_nonneg (fun w => (hg w).1) v p) (hh _).1
  apply (ENNReal.ofReal_eq_ofReal_iff (hpos true) (hpos false)).mp
  rw [ht,ht]
  simpa using gainLaw_tensor_symm hm (fun w => (hg w).1) v
    (ENNReal.measurable_ofReal.comp hn) (measurable_const (a := (1:ℝ≥0∞)))

theorem linear_product_gain {M B : ℝ} (hM : 0 ≤ M) {g h : V → ℝ}
    (hm : Measurable g) (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M)
    (hn : Measurable h) (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ B) (v : V) :
    (∫ p, linearGainTerm (fun w => g w * h w) g v p ∂pairVol) =
      2 * ∫ p, childTest g h v false p ∂pairVol := by
  have he (p : V × S) : linearGainTerm (fun w => g w * h w) g v p =
      childTest g h v true p + childTest g h v false p := by
    simp [linearGainTerm,childTest,childPair,gainTerm]
    ring
  simp_rw [he]
  rw [integral_add (integrable_childTest hM hm hg hn hh v true)
    (integrable_childTest hM hm hg hn hh v false), childTest_swap hM hm hg hn hh v,two_mul]

theorem impact_le (v : V) (p : V × S) :
    collisionKernel v p.1 p.2 ≤ ‖(childPair v p).2‖ + ‖p.1‖ := by
  have h : ‖(childPair v p).2 - p.1‖ = collisionKernel v p.1 p.2 := by
    rw [childPair]
    simp only [scatterRight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp p.2.property,mul_one,collisionKernel]
  rw [← h]
  exact norm_sub_le _ _

theorem gaussian_product (A b : ℝ) (u w : V) :
    maxwell8 A b u w = maxwell8 1 (3*b/4) u w * maxwell8 A (b/4) u w := by
  unfold maxwell8
  rw [one_mul,mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem firstMoment_bound {B : ℝ} {g : V → ℝ} (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B)
    (w : V) : (1+‖w‖)*g w ≤ 2*B := by
  have he : E w ≤ W w := by
    simpa only [W,pow_one] using pow_le_pow_right₀ (one_le_E w) (show 1 ≤ 4 by norm_num)
  have hl : 1+‖w‖ ≤ 2 * W w := by linarith [one_le_E w,norm_le_E w]
  linarith only [(hg w).2,mul_le_mul_of_nonneg_right hl (hg w).1]

theorem impact_test_bound {B : ℝ} (_hB : 0 ≤ B) {h : V → ℝ}
    (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ B) (v : V) (p : V × S) :
    rate v p * h (childPair v p).2 ≤ 2 * B * (1+‖p.1‖) := by
  let y := (childPair v p).2
  have h₁ := firstMoment_bound hh y
  have h₂ : h y ≤ 2*B := (le_mul_of_one_le_left (hh y).1 (le_add_of_nonneg_right
    (norm_nonneg y))).trans h₁
  have hk : rate v p ≤ ‖y‖ + ‖p.1‖ :=
    (div_le_self (collisionKernel_nonneg _ _ _) (by linarith [Real.pi_gt_three])).trans
      (impact_le v p)
  change rate v p * h y ≤ _
  linarith only [h₁,(hh y).1,mul_le_mul_of_nonneg_right hk (hh y).1,
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg p.1)]

theorem gaussian_child_bound {A b B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (u : V) {h : V → ℝ}
    (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ B) (v : V) (p : V × S) :
    childTest (maxwell8 A b u) h v false p ≤
      maxwell8 A b u v * (2 * B * ((1+‖p.1‖) * maxwell8 A b u p.1)) := by
  let g := maxwell8 A b u
  let y := (childPair v p).1
  let z := (childPair v p).2
  have he : g y * g z = g v * g p.1 :=
    gaussian_detailed_balance A b u v p.1 p.2 (mem_sphere_zero_iff_norm.mp p.2.property)
  have hn (w : V) : 0 ≤ g w := mul_nonneg hA (Real.exp_pos _).le
  change rate v p * g y * g z * h z ≤ g v * (2 * B * ((1+‖p.1‖) * g p.1))
  rw [mul_assoc (rate v p) (g y),he]
  have ht : rate v p * h z ≤ 2 * B * (1+‖p.1‖) := impact_test_bound hB hh v p
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (hn v) (hn p.1))]

theorem integrable_one_add_norm {B : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B) :
    Integrable (fun w => (1+‖w‖) * g w) volume := by
  simp only [add_mul,one_mul]
  exact (integrable_velocity_envelope hm hg).add (integrable_velocity_first_moment hm hg)

theorem gaussian_linear_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, positiveLinear (maxwell8 A b u) (maxwell8 1 (3*b/4) u) v ≤
      C * maxwell8 1 (3*b/4) u v := by
  let g := maxwell8 1 (3*b/4) u
  let h := maxwell8 A (b/4) u
  obtain ⟨M,hM,hg⟩ := maxwell8_bound zero_le_one (by positivity : 0 < 3*b/4) u
  obtain ⟨B,hB,hh⟩ := maxwell8_bound hA.le (by positivity : 0 < b/4) u
  have hm : Measurable g := (maxwell8_continuous _ _ _).measurable
  have hn : Measurable h := (maxwell8_continuous _ _ _).measurable
  let L := fun p : V × S => 2 * B * ((1+‖p.1‖) * g p.1)
  have hi : Integrable L pairVol :=
    ((integrable_one_add_norm hm hg).const_mul (2*B)).comp_fst sphereArea
  let D := ∫ p, L p ∂pairVol
  have hv := velocityMass_nonneg
  refine ⟨2 * |D| + 2*B*M*velocityMass + 1,by positivity,?_⟩
  intro v
  have ht : (∫ p, childTest g h v false p ∂pairVol) ≤ g v * D := by
    rw [show D = _ from rfl,← integral_const_mul]
    exact integral_mono (integrable_childTest hM hm hg hn hh v false)
      (hi.const_mul (g v)) (gaussian_child_bound zero_le_one hB u hh v)
  have hν := frequency_sixth (integrable_frequency8 hm hg) (fun w => (hg w).1)
    (sixth_le_eighth hg) v
  have h₁ : h v * frequency8 g v ≤ 2 * B * M * velocityMass := by
    have hx : (1+‖v‖) * h v ≤ 2 * B := firstMoment_bound hh v
    linarith only [mul_le_mul_of_nonneg_left hν (hh v).1,
      mul_le_mul_of_nonneg_right hx (mul_nonneg hM hv)]
  have he : maxwell8 A b u = fun w => g w * h w := funext (gaussian_product A b u)
  rw [he,positiveLinear,linear_product_gain hM hm hg hn hh]
  have h₀ : 0 ≤ g v := (hg v).1
  change 2 * (∫ p, childTest g h v false p ∂pairVol) + g v * h v * frequency8 g v ≤
    (2 * |D| + 2 * B * M * velocityMass + 1) * g v
  linarith only [ht,h₀,mul_le_mul_of_nonneg_left h₁ h₀,
    mul_le_mul_of_nonneg_left (le_abs_self D) h₀]

theorem gaussian_linear_gap {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ v, R ≤ E v →
      positiveLinear (maxwell8 A b u) (maxwell8 1 (3*b/4) u) v ≤
        η * frequency8 (maxwell8 A b u) v * maxwell8 1 (3*b/4) u v := by
  obtain ⟨C,hC,hg⟩ := gaussian_linear_bound hA hb u
  obtain ⟨c,hc,hν⟩ := maxwell8_frequency_lower hA hb u
  let D := C / (η*c)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨1+D^2,by positivity,?_⟩
  intro v hv
  have hx : D ≤ ‖v‖ := le_of_sq_le_sq (by unfold E at hv; linarith) (norm_nonneg _)
  have hl : C ≤ ‖v‖ * (η*c) := (div_le_iff₀ (by positivity)).mp hx
  exact (hg v).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hl,mul_le_mul_of_nonneg_left (hν v) hη.le,mul_pos hη hc])
    (maxwell8_pos zero_lt_one _ _ _).le)

end HardSpheres
