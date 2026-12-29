import HardSpheres.GaussianGain

/-! Pointwise expansion of the hard-sphere collision operator.
The signed integrals are absolutely convergent. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HardSpheres

def linearPart (g h : V → ℝ) (v : V) :=
  (∫ p, linearGainTerm g h v p ∂pairVol) - g v * frequency8 h v

theorem velocityQ_expansion {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {g h : V → ℝ}
    (hm : Measurable g) (hn : Measurable h) (hg : ∀ w, W w * |g w| ≤ B)
    (hh : ∀ w, W w * |h w| ≤ C) (e : ℝ) (v : V) :
    velocityQ (fun w => g w + e * h w) v = velocityQ g v +
      e * (linearPart g h v - frequency8 g v * h v + e * velocityQ h v) := by
  have hν : frequency8 (fun w => g w + e * h w) v = frequency8 g v + e * frequency8 h v := by
    have he (w : V) : ‖v-w‖ * (g w + e * h w) = ‖v-w‖ * g w + e * (‖v-w‖ * h w) := by ring
    unfold frequency8
    simp_rw [he]
    rw [integral_add (signed_integrable_frequency hm hg v)
      ((signed_integrable_frequency hn hh v).const_mul e),integral_const_mul]
  have hG : GainV (fun w => g w + e * h w) v = GainV g v +
      e * (∫ p, linearGainTerm g h v p ∂pairVol) + e^2 * GainV h v := by
    have he (p : V × S) : gainTerm (fun w => g w + e * h w) v p = gainTerm g v p +
        e * linearGainTerm g h v p + e^2 * gainTerm h v p := by
      simp only [gainTerm,linearGainTerm,childPair]
      ring
    have hi := signed_integrable_gain hB hm hg v
    have hj := (integrable_linearGainTerm hm hn hg hh v).const_mul e
    have hk := (signed_integrable_gain hC hn hh v).const_mul (e^2)
    unfold GainV
    simp_rw [he]
    rw [← integral_const_mul e,← integral_const_mul (e^2),← integral_add' hi hj,
      ← integral_add' (hi.add hj) hk]
    rfl
  unfold velocityQ linearPart
  rw [hG,hν]
  ring

theorem positiveLinear_add {B C D : ℝ} {g h k : V → ℝ}
    (hm : Measurable g) (hn : Measurable h) (ho : Measurable k)
    (hg : ∀ w, W w * |g w| ≤ B) (hh : ∀ w, W w * |h w| ≤ C)
    (hk : ∀ w, W w * |k w| ≤ D) (s t : ℝ) (v : V) :
    positiveLinear g (fun w => s*h w + t*k w) v =
      s * positiveLinear g h v + t * positiveLinear g k v := by
  have hν : frequency8 (fun w => s*h w + t*k w) v = s*frequency8 h v + t*frequency8 k v := by
    have he (w : V) : ‖v-w‖ * (s*h w + t*k w) =
        s * (‖v-w‖ * h w) + t * (‖v-w‖ * k w) := by ring
    unfold frequency8
    simp_rw [he]
    rw [integral_add ((signed_integrable_frequency hn hh v).const_mul s)
      ((signed_integrable_frequency ho hk v).const_mul t),integral_const_mul,integral_const_mul]
  have he (p : V × S) : linearGainTerm g (fun w => s*h w + t*k w) v p =
      s * linearGainTerm g h v p + t * linearGainTerm g k v p := by unfold linearGainTerm; ring
  unfold positiveLinear
  simp_rw [he,hν]
  rw [integral_add ((integrable_linearGainTerm hm hn hg hh v).const_mul s)
    ((integrable_linearGainTerm hm ho hg hk v).const_mul t),integral_const_mul,integral_const_mul]
  ring

theorem linearPart_le_positive {B C : ℝ} {g h k : V → ℝ}
    (hm : Measurable g) (ho : Measurable k)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B)
    (hk : ∀ w, 0 ≤ k w ∧ W w * k w ≤ C) (he : ∀ w, |h w| ≤ k w) (v : V) :
    |linearPart g h v| ≤ positiveLinear g k v := by
  have h₁ : |∫ p, linearGainTerm g h v p ∂pairVol| ≤ ∫ p, linearGainTerm g k v p ∂pairVol := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le
      (integrable_linearGainTerm hm ho (abs_velocity_bound hg) (abs_velocity_bound hk) v)
    filter_upwards [] with p
    rw [Real.norm_eq_abs,linearGainTerm,linearGainTerm,abs_mul,abs_of_nonneg (rate_nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ (rate_nonneg _ _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hg _).1,abs_of_nonneg (hg _).1]
    exact add_le_add (mul_le_mul_of_nonneg_left (he _) (hg _).1)
      (mul_le_mul_of_nonneg_right (he _) (hg _).1)
  have h₂ : |frequency8 h v| ≤ frequency8 k v := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (integrable_frequency8 ho hk v)
    filter_upwards [] with w
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (he w) (norm_nonneg _)
  unfold linearPart positiveLinear
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul,abs_of_nonneg (hg v).1]
  exact mul_le_mul_of_nonneg_left h₂ (hg v).1

theorem fullQ_fiber {f : Slice} (z : Z) (hi : Integrable (inLoss f z) pairVol) :
    fullQ f z = velocityQ (fiber f z.1) z.2 := by
  rw [fullQ,loss_eq_frequency f z hi]
  rfl

theorem maxwell8_velocityQ {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (u v : V) :
    velocityQ (maxwell8 A b u) v = 0 := by
  obtain ⟨_,hB,hg⟩ := equilibrium8_polynomial hA hb u 4
  have he := equilibrium8_collision A b u (0,v)
  rw [fullQ_fiber _ (integrable_inputs hB (equilibrium8_measurable A b u) hg (0,v)).2] at he
  exact he

end HardSpheres
