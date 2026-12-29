import HardSpheres.Frequency

/-! Quadratic gain and loss on signed perturbations. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HardSpheres

theorem flux_le_frequency {g : V → ℝ} {M : ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    (∫ p, fluxTerm g v p) ≤ frequency8 g v := by
  apply integral_mono (integrable_fluxTerm hm hg v) (integrable_frequency8 hm hg v)
  intro w
  rw [fluxTerm_eq]
  apply mul_le_mul_of_nonneg_right _ (hg w).1
  unfold fluxSpeed
  split
  · exact axialDist_le _ _
  exact norm_nonneg _

theorem full_gain_frequency {g : V → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B) (v : V) :
    W v * GainV g v ≤ B * (1 + gainFluxConstant) * frequency8 g v := by
  have h := direct_gain_bound hB hm hg hm hg v (fun _ => le_rfl)
  have ht := mul_le_mul_of_nonneg_left (flux_le_frequency hm hg v)
    (mul_nonneg hB gainFluxConstant_pos.le)
  unfold gainMain at h
  unfold GainV
  linarith only [ht,h,mul_nonneg hB (frequency8_nonneg (fun w => (hg w).1) v)]

theorem signed_velocityQ_bound {g : V → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : Measurable g)
    (hg : ∀ w, W w * |g w| ≤ B) (v : V) :
    W v * |velocityQ g v| ≤ B * (2 + gainFluxConstant) * frequency8 (fun w => |g w|) v := by
  let h := fun w => |g w|
  have hh (w : V) : 0 ≤ h w ∧ W w * h w ≤ B := ⟨abs_nonneg _,hg w⟩
  have hx : |GainV g v| ≤ GainV h v := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (integrable_gainTerm hB hm.abs hh v)
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs,abs_gainTerm])
  have hν : |frequency8 g v| ≤ frequency8 h v := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (integrable_frequency8 hm.abs hh v)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)])
  have hu := mul_le_mul_of_nonneg_left ((abs_sub (GainV g v) (g v * frequency8 g v)).trans
    (add_le_add hx ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hν (abs_nonneg _)))))
    (W_pos v).le
  have hf := mul_le_mul_of_nonneg_right (hg v) (frequency8_nonneg (fun w => (hh w).1) v)
  unfold velocityQ
  linarith only [hu,hf,full_gain_frequency hB hm.abs hh v]

theorem quadratic_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : V → ℝ} {M D : ℝ}, Measurable g → 0 ≤ M → 0 ≤ D →
      (∀ w, W w * |g w| ≤ M) → (∀ w, E w^3 * |g w| ≤ D) → ∀ v,
      W v * |velocityQ g v| ≤ C * M * D * frequency8 (maxwell8 A b u) v := by
  obtain ⟨C,hC,hν⟩ := frequency_comparison hA hb u
  have hp := gainFluxConstant_pos
  refine ⟨(2+gainFluxConstant)*C,by positivity,?_⟩
  intro g M D hm hM hD hg hd v
  refine (signed_velocityQ_bound hM hm hg v).trans ?_
  refine (mul_le_mul_of_nonneg_left (hν hm.abs (fun w => ⟨abs_nonneg _,hg w⟩) hD hd v)
    (by positivity : 0 ≤ M*(2+gainFluxConstant))).trans_eq ?_
  ring

theorem mixed_term_bound {g h : V → ℝ} {B C : ℝ}
    (hg : ∀ w, W w * |g w| ≤ B) (hh : ∀ w, W w * |h w| ≤ C)
    (v : V) (p : V × S) :
    |linearGainTerm g h v p| ≤ (2*B*C) * gainTerm eighthProfile v p := by
  let x := (childPair v p).1
  let y := (childPair v p).2
  have hl (w : V) := bound_by_eighthProfile hg w
  have hr (w : V) := bound_by_eighthProfile hh w
  have h₁ := mul_le_mul (hl x) (hr y) (abs_nonneg _) ((abs_nonneg _).trans (hl x))
  have h₂ := mul_le_mul (hr x) (hl y) (abs_nonneg _) ((abs_nonneg _).trans (hr x))
  have h₃ := abs_add_le (g x * h y) (h x * g y)
  rw [abs_mul,abs_mul] at h₃
  rw [linearGainTerm,abs_mul,abs_of_nonneg (rate_nonneg _ _)]
  change rate v p * |g x * h y + h x * g y| ≤
    2*B*C * (rate v p * eighthProfile x * eighthProfile y)
  refine (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add h₁ h₂)) (rate_nonneg _ _)).trans_eq ?_
  ring

theorem measurable_linearGainTerm {g h : V → ℝ} (hm : Measurable g) (hn : Measurable h)
    (v : V) : Measurable (linearGainTerm g h v) := by
  have hx := measurable_fst.comp (measurable_childPair v)
  have hy := measurable_snd.comp (measurable_childPair v)
  have hq : Measurable (rate v) := by
    unfold rate OAI.BoltzmannNonuniqueness.collisionKernel OAI.BoltzmannNonuniqueness.normalComponent
    fun_prop
  exact hq.mul (((hm.comp hx).mul (hn.comp hy)).add ((hn.comp hx).mul (hm.comp hy)))

theorem integrable_linearGainTerm {g h : V → ℝ} {B C : ℝ}
    (hm : Measurable g) (hn : Measurable h)
    (hg : ∀ w, W w * |g w| ≤ B) (hh : ∀ w, W w * |h w| ≤ C) (v : V) :
    Integrable (linearGainTerm g h v) pairVol := by
  apply ((integrable_gainTerm zero_le_one eighthProfile_measurable eighthProfile_bound v).const_mul
    (2*B*C)).mono' (measurable_linearGainTerm hm hn v).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact mixed_term_bound hg hh v p

def positiveLinear (g h : V → ℝ) (v : V) :=
  (∫ p, linearGainTerm g h v p ∂pairVol) + g v * frequency8 h v

theorem abs_velocity_bound {g : V → ℝ} {B : ℝ}
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B) (w : V) : W w * |g w| ≤ B := by
  rw [abs_of_nonneg (hg w).1]
  exact (hg w).2

end HardSpheres
