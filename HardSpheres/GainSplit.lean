import HardSpheres.Direct
import HardSpheres.PlaneBounds

/-! The gain integral on ordered pairs of collision velocities. -/

noncomputable section
open MeasureTheory Set Filter Topology
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
open scoped ENNReal
namespace HardSpheres

theorem fluxTerm_eq (g : V → ℝ) (v p : V) :
    fluxTerm g v p = fluxSpeed v p * g p := by
  unfold fluxTerm fluxSpeed axialDist
  split <;> simp

theorem fluxTerm_nonneg {g : V → ℝ} (hg : ∀ w, 0 ≤ g w) (v p : V) :
    0 ≤ fluxTerm g v p := by
  rw [fluxTerm_eq]
  exact mul_nonneg (fluxSpeed_nonneg _ _) (hg _)

def keptRegion (v : V) (P : Set V) := gainRegion v ∩ (Prod.fst ⁻¹' P)

theorem measurableSet_keptRegion (v : V) {P : Set V} (hp : MeasurableSet P) :
    MeasurableSet (keptRegion v P) :=
  (measurableSet_gainRegion v).inter (measurable_fst hp)

theorem planeCost_kept (g : V → ℝ) (v p : V) (P : Set V) :
    planeCost g v (keptRegion v P) p =
      P.indicator (fun y => planeCost g v (gainRegion v) y) p := by
  by_cases h : p ∈ P
  · rw [indicator_of_mem h,planeCost,planeCost]
    congr 1
    apply lintegral_congr
    intro ab
    by_cases hx : (p, chart v p ab.1 ab.2) ∈ gainRegion v
    · rw [indicator_of_mem (show (p, chart v p ab.1 ab.2) ∈ keptRegion v P from ⟨hx,h⟩),
        indicator_of_mem hx]
    · rw [indicator_of_notMem (show (p, chart v p ab.1 ab.2) ∉ keptRegion v P from
        fun h => hx h.1),indicator_of_notMem hx]
  simp [planeCost,keptRegion,indicator,h]

def gainMain (B : ℝ) (g h : V → ℝ) (v : V) :=
  B * (15 / 16 * frequency8 g v + gainFluxConstant * (∫ p, fluxTerm h v p))

theorem gainMain_nonneg {B : ℝ} (hB : 0 ≤ B) {g h : V → ℝ} (hg : ∀ w, 0 ≤ g w)
    (hh : ∀ w, 0 ≤ h w) (v : V) : 0 ≤ gainMain B g h v :=
  mul_nonneg hB (add_nonneg (mul_nonneg (by norm_num) (frequency8_nonneg hg v))
    (mul_nonneg gainFluxConstant_pos.le (integral_nonneg (fluxTerm_nonneg hh v))))

theorem chartLaw_kept {B C : ℝ} (hB : 0 ≤ B) {g h : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B) (hn : Measurable h)
    (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ C) (v : V) {P : Set V} (hp : MeasurableSet P)
    (he : ∀ p ∈ P, fluxTerm g v p ≤ fluxTerm h v p) :
    ENNReal.ofReal (W v) * (2 * chartLaw g v (keptRegion v P)) ≤
      ENNReal.ofReal (gainMain B g h v) := by
  have hi := (integrable_frequency8 hm hg v).const_mul (15 / 16 : ℝ)
  have hj := (integrable_fluxTerm hn hh v).const_mul gainFluxConstant
  let R := fun p => B * (15 / 16 * (‖v-p‖ * g p) + gainFluxConstant * fluxTerm h v p)
  have hR : Integrable R volume := (hi.add hj).const_mul B
  have hpos (p : V) : 0 ≤ R p := by
    have := (hg p).1
    have := gainFluxConstant_pos
    have := fluxTerm_nonneg (fun w => (hh w).1) v p
    unfold R
    positivity
  have heq : gainMain B g h v = ∫ p, R p := by
    unfold gainMain frequency8 R
    rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul]
  rw [twice_weighted_chartLaw hm v (measurableSet_keptRegion v hp),heq,
    ofReal_integral_eq_lintegral_ofReal hR (Eventually.of_forall hpos)]
  apply lintegral_mono
  intro p
  dsimp only
  rw [planeCost_kept]
  by_cases hx : p ∈ P
  · rw [indicator_of_mem hx]
    refine (mul_le_mul_right (normalized_planeCost_le hB hm hg v p) _).trans ?_
    rw [← ENNReal.ofReal_mul (hg p).1]
    apply ENNReal.ofReal_le_ofReal
    have hx' := mul_le_mul_of_nonneg_left (he p hx)
      (mul_nonneg hB gainFluxConstant_pos.le)
    rw [fluxTerm_eq g] at hx'
    unfold R
    linarith only [hx']
  simp [hx]

theorem direct_gain_bound {B C : ℝ} (hB : 0 ≤ B)
    {g h : V → ℝ} (hm : Measurable g) (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B)
    (hn : Measurable h) (hh : ∀ w, 0 ≤ h w ∧ W w * h w ≤ C) (v : V)
    (he : ∀ p, fluxTerm g v p ≤ fluxTerm h v p) :
    W v * (∫ p, gainTerm g v p ∂pairVol) ≤ gainMain B g h v := by
  have hp := gainMain_nonneg hB (fun w => (hg w).1) (fun w => (hh w).1) v
  apply (ENNReal.ofReal_le_ofReal_iff hp).mp
  rw [ENNReal.ofReal_mul (W_pos v).le,← gainLaw_univ hB hm hg v]
  have hu (q : V × V) : q ∈ keptRegion v univ ∨ q.swap ∈ keptRegion v univ :=
    (gainRegion_cover v q).imp (fun h => ⟨h,mem_univ _⟩) (fun h => ⟨h,mem_univ _⟩)
  exact (mul_le_mul_right (gainLaw_le_twice_chartLaw hB hm hg v
    (measurableSet_keptRegion v MeasurableSet.univ) hu) _).trans
    (chartLaw_kept hB hm hg hn hh v MeasurableSet.univ (fun p _ => he p))

end HardSpheres
