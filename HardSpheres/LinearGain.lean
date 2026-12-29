import HardSpheres.Maxwellian
import HardSpheres.GainSplit

/-! Strict coefficient for the part of the linearized gain with a low-energy
Maxwellian input. Keep the two orientations in a single symmetric integral. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
open scoped ENNReal
namespace HardSpheres

def lowSet (v : V) := {w : V | E w ≤ (1 / 256 : ℝ)^2 * E v}

theorem measurableSet_lowSet (v : V) : MeasurableSet (lowSet v) :=
  measurableSet_le measurable_E measurable_const

def lowHigh (v : V) := lowSet v ×ˢ (lowSet v)ᶜ

theorem measurableSet_lowHigh (v : V) : MeasurableSet (lowHigh v) :=
  (measurableSet_lowSet v).prod (measurableSet_lowSet v).compl

def splice8 (g : V → ℝ) (v w : V) :=
  if E w ≤ (1 / 256 : ℝ)^2 * E v then g w else eighthProfile w

theorem measurable_splice8 {g : V → ℝ} (hm : Measurable g) (v : V) :
    Measurable (splice8 g v) :=
  Measurable.ite (measurableSet_lowSet v) hm eighthProfile_measurable

theorem splice8_bound {M : ℝ} {g : V → ℝ} (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v w : V) :
    0 ≤ splice8 g v w ∧ W w * splice8 g v w ≤ max M 1 := by
  unfold splice8
  split
  · exact ⟨(hg w).1,(hg w).2.trans (le_max_left _ _)⟩
  exact ⟨(eighthProfile_bound w).1,(eighthProfile_bound w).2.trans (le_max_right _ _)⟩

theorem splice_planeCost (g : V → ℝ) (v p : V) :
    planeCost (splice8 g v) v (lowHigh v) p = planeCost eighthProfile v (lowHigh v) p := by
  unfold planeCost
  congr 1
  apply lintegral_congr
  intro y
  by_cases h : (p,chart v p y.1 y.2) ∈ lowHigh v
  · rw [splice8,ite_eq_right (show ¬ E (chart v p y.1 y.2) ≤ (1/256:ℝ)^2 * E v from h.2)]
  rw [indicator_of_notMem h,mul_zero,mul_zero]

theorem lowHigh_cost (v p : V) :
    ENNReal.ofReal (2 / Real.pi) * planeCost eighthProfile v (lowHigh v) p ≤
      ENNReal.ofReal (15 / 16 * ‖v-p‖) := by
  by_cases hp : p ∈ lowSet v
  · by_cases hn : normal v p = 0
    · simp [planeCost, hn]
    refine (mul_le_mul_right (planeCost_small zero_le_one eighthProfile_measurable
      eighthProfile_bound v p (lowHigh v) hp hn) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Real.pi)]
    exact ENNReal.ofReal_le_ofReal (by simpa using small_cost_arithmetic zero_le_one (norm_nonneg (v-p)))
  have he : planeCost eighthProfile v (lowHigh v) p = 0 := by
    rw [planeCost]
    have hz (q : V) : (p,q) ∉ lowHigh v := fun h => hp h.1
    simp [indicator_of_notMem,hz]
  simp [he]

theorem lowHigh_chart {M : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    ENNReal.ofReal (W v) * (2 * chartLaw (splice8 g v) v (lowHigh v)) ≤
      ENNReal.ofReal (15/16 * frequency8 g v) := by
  have hi := (integrable_frequency8 hm hg v).const_mul (15/16:ℝ)
  have hn (p : V) : 0 ≤ 15 / 16 * (‖v-p‖ * g p) :=
    mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (hg p).1)
  rw [twice_weighted_chartLaw (measurable_splice8 hm v) v (measurableSet_lowHigh v),frequency8,
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  apply lintegral_mono
  intro p
  dsimp only
  rw [splice_planeCost]
  by_cases hp : p ∈ lowSet v
  · rw [splice8,ite_eq_left (show E p ≤ (1/256:ℝ)^2 * E v from hp)]
    refine (mul_le_mul_right (lowHigh_cost v p) _).trans ?_
    rw [← ENNReal.ofReal_mul (hg p).1]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have he : planeCost eighthProfile v (lowHigh v) p = 0 := by
    rw [planeCost]
    have hz (q : V) : (p,q) ∉ lowHigh v := fun h => hp h.1
    simp [indicator_of_notMem,hz]
  simp [he]

def restrictedGain (A : Set (V × V)) (g : V → ℝ) (v : V) :=
  (childPair v ⁻¹' A).indicator (gainTerm g v)

theorem gainLaw_restricted {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) {A : Set (V × V)} (ha : MeasurableSet A) :
    gainLaw g v A = ENNReal.ofReal (∫ p, restrictedGain A g v p ∂pairVol) := by
  have hi := (integrable_gainTerm hM hm hg v).indicator (measurable_childPair v ha)
  have hp (p : V × S) : 0 ≤ restrictedGain A g v p :=
    indicator_nonneg (fun p _ => gainTerm_nonneg (fun w => (hg w).1) v p) p
  rw [restrictedGain,ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp),
    ← lintegral_indicator_one ha,gainLaw_lintegral hm v (show Measurable (A.indicator (1 : V × V → ℝ≥0∞)) from measurable_one.indicator ha)]
  apply lintegral_congr
  intro p
  by_cases h : childPair v p ∈ A <;> simp [indicator,h]

def lowPair (v : V) := lowHigh v ∪ Prod.swap ⁻¹' lowHigh v

theorem measurableSet_lowPair (v : V) : MeasurableSet (lowPair v) :=
  (measurableSet_lowHigh v).union (measurable_swap (measurableSet_lowHigh v))

theorem sharp_low_gain {M : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    W v * (∫ p, restrictedGain (lowPair v) (splice8 g v) v p ∂pairVol) ≤
      15/16 * frequency8 g v := by
  have hB : 0 ≤ max M 1 := zero_le_one.trans (le_max_right _ _)
  have hs := measurable_splice8 hm v
  have hb := splice8_bound hg v
  have ha := measurableSet_lowHigh v
  have h₁ : gainLaw (splice8 g v) v (lowPair v) ≤ 2 * chartLaw (splice8 g v) v (lowHigh v) := by
    refine (measure_union_le (lowHigh v) (Prod.swap ⁻¹' lowHigh v)).trans_eq ?_
    rw [gainLaw_region_symm hB hs hb v ha,gainLaw_eq_chartLaw hB hs hb v,two_mul]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (frequency8_nonneg (fun w => (hg w).1) v))).mp
  rw [ENNReal.ofReal_mul (W_pos v).le,← gainLaw_restricted hB hs hb v (measurableSet_lowPair v)]
  exact (mul_le_mul_right h₁ _).trans (lowHigh_chart hm hg v)

def linearGainTerm (g h : V → ℝ) (v : V) (p : V × S) :=
  rate v p * (g (childPair v p).1 * h (childPair v p).2 +
    h (childPair v p).1 * g (childPair v p).2)

theorem not_two_low (v : V) (p : V × S) :
    (childPair v p).1 ∈ lowSet v → (childPair v p).2 ∉ lowSet v := by
  intro h₁ h₂
  change E (scatterLeft v p.1 p.2) ≤ (1/256:ℝ)^2 * E v at h₁
  change E (scatterRight v p.1 p.2) ≤ (1/256:ℝ)^2 * E v at h₂
  linarith [scatter_E v p.1 p.2,E_pos v,E_pos p.1]

theorem linear_low_eq (g : V → ℝ) (v : V) (p : V × S) :
    linearGainTerm ((lowSet v).indicator g) eighthProfile v p =
      restrictedGain (lowPair v) (splice8 g v) v p := by
  change rate v p * _ = (childPair v ⁻¹' lowPair v).indicator (gainTerm (splice8 g v) v) p
  have hx (w : V) : splice8 g v w = if E w ≤ (1/256:ℝ)^2 * E v then g w else eighthProfile w := rfl
  have hy (w : V) : w ∈ lowSet v ↔ E w ≤ (1/256:ℝ)^2 * E v := Iff.rfl
  have hn := not_two_low v p
  by_cases hl : (childPair v p).1 ∈ lowSet v
  · have hr := hn hl
    have ha : childPair v p ∈ lowPair v := Or.inl ⟨hl,hr⟩
    rw [indicator_of_mem hl,indicator_of_notMem hr,
      indicator_of_mem (show p ∈ childPair v ⁻¹' lowPair v from ha)]
    change _ = rate v p * splice8 g v (childPair v p).1 * splice8 g v (childPair v p).2
    rw [hx,hx,ite_eq_left ((hy _).mp hl),ite_eq_right (mt (hy _).mpr hr)]
    ring
  by_cases hr : (childPair v p).2 ∈ lowSet v
  · have ha : childPair v p ∈ lowPair v := Or.inr ⟨hr,hl⟩
    rw [indicator_of_notMem hl,indicator_of_mem hr,
      indicator_of_mem (show p ∈ childPair v ⁻¹' lowPair v from ha)]
    change _ = rate v p * splice8 g v (childPair v p).1 * splice8 g v (childPair v p).2
    rw [hx,hx,ite_eq_right (mt (hy _).mpr hl),ite_eq_left ((hy _).mp hr)]
    ring
  have ha : p ∉ childPair v ⁻¹' lowPair v := fun h => h.elim (fun h => hl h.1) (fun h => hr h.1)
  rw [indicator_of_notMem hl,indicator_of_notMem hr,indicator_of_notMem ha]
  ring

end HardSpheres
