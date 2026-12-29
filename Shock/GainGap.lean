import HardSpheres
import Shock.Positive

/-! Exclusion of a negative weighted minimum at a stationary slice. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
namespace Shock

theorem frequency_error {f g : V → ℝ} (v : V) (δ : ℝ)
    (hf : Integrable (fun w => ‖v-w‖ * f w)) (hg : Integrable (fun w => ‖v-w‖ * g w))
    (h : ∀ w, f w ≤ g w + δ * eighthProfile w) :
    frequency8 f v ≤ frequency8 g v + δ * frequency8 eighthProfile v := by
  have he := integrable_frequency8 eighthProfile_measurable eighthProfile_bound v
  rw [frequency8,frequency8,frequency8,← integral_const_mul,← integral_add hg (he.const_mul δ)]
  apply integral_mono hf (hg.add (he.const_mul δ))
  intro w
  exact (mul_le_mul_of_nonneg_left (h w) (norm_nonneg _)).trans_eq (by simp only [Pi.add_apply]; ring)

def positivePart (g : Y) (w : V) := max (phys g w) 0

theorem positivePart_bound (g : Y) (w : V) :
    0 ≤ positivePart g w ∧ W w * positivePart g w ≤ ‖g‖ :=
  ⟨le_max_right _ _, (mul_le_mul_of_nonneg_left
    (max_le (le_abs_self _) (abs_nonneg _)) (W_pos _).le).trans (phys_bound g w)⟩

theorem positivePart_measurable (g : Y) : Measurable (positivePart g) :=
  (phys_continuous g).measurable.max measurable_const

theorem negative_product {x y a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : -a ≤ x) (hy : -b ≤ y) :
    -(max x 0 * b + a * max y 0) ≤ x*y := by
  rcases le_total x 0 with h|h <;> rcases le_total y 0 with k|k
  · rw [max_eq_right h,max_eq_right k]
    nlinarith
  · rw [max_eq_right h,max_eq_left k]
    nlinarith
  · rw [max_eq_left h,max_eq_right k]
    nlinarith
  · rw [max_eq_left h,max_eq_left k]
    nlinarith

theorem negative_gain (g : Y) {D : ℝ} (hD : 0 ≤ D) (hmin : ∀ w, -D ≤ g.val w) (v : V) :
    -D * (∫ p, linearGainTerm (positivePart g) eighthProfile v p ∂pairVol) ≤ GainV (phys g) v := by
  have hi := integrable_linearGainTerm (positivePart_measurable g) eighthProfile_measurable
    (abs_velocity_bound (positivePart_bound g)) (abs_velocity_bound eighthProfile_bound) v
  have hl (w : V) : -(D * eighthProfile w) ≤ phys g w := by
    rw [eighthProfile,← div_eq_mul_inv,← neg_div,phys]
    exact div_le_div_of_nonneg_right (hmin w) (W_pos w).le
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul (-D)) (gain_integrable g v)
  intro p
  let a := (childPair v p).1
  let b := (childPair v p).2
  have he (w : V) := mul_nonneg hD (eighthProfile_bound w).1
  have hp := negative_product (he a) (he b) (hl a) (hl b)
  change -D * (rate v p * (max (phys g a) 0 * eighthProfile b +
    eighthProfile a * max (phys g b) 0)) ≤ rate v p * phys g a * phys g b
  linarith only [mul_le_mul_of_nonneg_left hp (rate_nonneg v p)]

def NoNegativeMin (g : Y) :=
  ∀ v, g.val v < 0 → (∀ w, g.val v ≤ g.val w) → velocityQ (phys g) v ≠ 0

theorem strict_gap_excludes_min (g : Y) (v : V) (hn : g.val v < 0)
    (hm : ∀ w, g.val v ≤ g.val w)
    (hg : W v * (∫ p, linearGainTerm (positivePart g) eighthProfile v p ∂pairVol) <
      frequency8 (phys g) v) : velocityQ (phys g) v ≠ 0 := by
  intro hz
  have hl := negative_gain g (D := -g.val v) (by linarith) (by simpa using hm) v
  rw [neg_neg] at hl
  have he := congrArg (W v * ·) (sub_eq_zero.mp hz)
  rw [← mul_assoc,weighted_phys] at he
  linarith only [he,mul_le_mul_of_nonneg_left hl (W_pos v).le,
    mul_lt_mul_of_neg_left hg hn]

theorem Positive.envelope {f : Y} (hf : Positive f) (w : V) :
    0 ≤ phys f w ∧ W w * phys f w ≤ ‖f‖ :=
  ⟨(hf w).le, by simpa only [abs_of_pos (hf w)] using phys_bound f w⟩

theorem Positive.frequency_floor {f : Y} (hf : Positive f) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * (1+‖v‖) ≤ frequency8 (phys f) v :=
  positive_frequency_lower (phys_continuous f) (fun w => ⟨hf w,(hf.envelope w).2⟩)

/-- For every strictly positive slice the large velocity gap persists under
small signed perturbations. The estimate is linear in the size of the tail. -/
theorem Positive.gap {f : Y} (hf : Positive f) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ ∀ g : Y, dist g f < δ → ∀ v, R ≤ E v →
      W v * (∫ p, linearGainTerm (positivePart g) eighthProfile v p ∂pairVol) <
        frequency8 (phys g) v := by
  obtain ⟨c,hc,hν⟩ := hf.frequency_floor
  let K := 17 + 64 * (1+gainFluxConstant)
  have hK : 0 < K := by have := gainFluxConstant_pos; unfold K; positivity
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hc (K * velocityMass)
  obtain ⟨R,hR,ht⟩ := uniform_tails (isCompact_singleton (x := f)) hδ
  refine ⟨δ,256^2 * R,hδ,by positivity,?_⟩
  intro g hgf v hv
  have herr (w : V) : |phys g w - phys f w| ≤ δ * eighthProfile w := by
    rw [← phys_sub]
    apply bound_by_eighthProfile
    intro p
    exact (phys_bound _ _).trans ((dist_eq_norm g f).symm.le.trans hgf.le)
  have hfg (w : V) : phys f w ≤ positivePart g w + δ * eighthProfile w := by
    unfold positivePart
    linarith only [(abs_le.mp (herr w)).1,le_max_left (phys g w) 0]
  have hgh (w : V) : positivePart g w ≤ phys g w + δ * eighthProfile w := by
    exact max_le (le_add_of_nonneg_right (mul_nonneg hδ.le (eighthProfile_bound w).1))
      (by linarith only [(abs_le.mp (herr w)).1,hf w])
  have hm := positivePart_measurable g
  have hh := positivePart_bound g
  have hi := integrable_frequency8 hm hh v
  have h₁ := frequency_error v δ (frequency_integrable f v) hi hfg
  have h₂ := frequency_error v δ hi (frequency_integrable g v) hgh
  have ht' (w : V) (hw : w ∉ lowSet v) : W w * positivePart g w ≤ 2 * δ := by
    have hw' : (1/256:ℝ)^2 * E v < E w := lt_of_not_ge hw
    have hw'' := ht f (mem_singleton _) w (by linarith)
    have h := (coord_dist g f w).trans_lt hgf
    unfold positivePart
    rw [mul_max_of_nonneg _ _ (W_pos w).le,mul_zero,weighted_phys]
    exact max_le (by linarith [(abs_lt.mp h).2,(abs_le.mp hw'').2]) (by positivity)
  have hu := linear_gain_split hm hh v (show 0 ≤ 2*δ by positivity) ht'
  have hb := frequency_sixth (integrable_frequency8 eighthProfile_measurable eighthProfile_bound)
    (fun w => (eighthProfile_bound w).1) (sixth_le_eighth eighthProfile_bound) v
  have hl : K * δ * frequency8 eighthProfile v < frequency8 (phys f) v := by
    refine lt_of_lt_of_le ?_ (hν v)
    linarith only [mul_le_mul_of_nonneg_left hb (mul_pos hK hδ).le,
      mul_lt_mul_of_pos_right hsmall (show 0 < 1+‖v‖ by positivity)]
  unfold K at hl
  linarith only [hu,h₁,h₂,hl]

theorem Positive.interior {f : Y} (hf : Positive f) : f ∈ interior {g | NoNegativeMin g} := by
  obtain ⟨δ,R,hδ,hR,hg⟩ := hf.gap
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ (map_continuous f.val).continuousOn
  have hp : 0 < f.val w := by rw [← weighted_phys]; exact mul_pos (W_pos _) (hf w)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨min δ (f.val w),lt_min hδ hp,?_⟩)
  intro g h
  obtain ⟨hd,he⟩ := lt_min_iff.mp (Metric.mem_ball.mp h)
  intro v hn hm
  apply strict_gap_excludes_min g v hn hm
  apply hg g hd v
  by_contra! hv
  have h₁ := hw (show v ∈ Metric.closedBall (0:V) R by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_E v).trans hv.le)
  change f.val w ≤ f.val v at h₁
  linarith only [h₁, hn, (abs_lt.mp ((coord_dist g f v).trans_lt he)).1]

end Shock
