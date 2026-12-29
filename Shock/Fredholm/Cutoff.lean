import Shock.Fredholm.Graph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction ContDiff
namespace Shock.Fredholm

/-- Cutoffs of arbitrarily small slope. The radius is chosen before the center. -/
theorem exists_slow_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ c : ℝ, ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ f c = 1 ∧
      (∀ t, ‖f t‖ ≤ 1) ∧ (∀ t, ‖deriv f t‖ ≤ ε) ∧ (∀ t, R < |t-c| → f t = 0) := by
  let b : ℝ → ℝ := fun t => Real.smoothTransition (1 - t^2)
  have hb : ContDiff ℝ 1 b := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2))
  have hz (t : ℝ) (ht : 1 < |t|) : b t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [sq_abs t]
  have hs : HasCompactSupport b := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro t ht
    exact hz t (lt_of_not_ge fun h => ht (abs_le.mp h))
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous (hb.continuous_deriv le_rfl)
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt hε C
  refine ⟨1/r, by positivity, fun c => ⟨fun t => b ((t-c)*r),
    hb.comp ((contDiff_id.sub contDiff_const).mul contDiff_const), ?_, ?_, ?_, ?_⟩⟩
  · simp [b]
  · intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · intro t
    have hd := ((hb.differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id' t).sub_const c).mul_const r)
    rw [show (fun t => b ((t-c)*r)) = b ∘ (fun t => (t-c)*r) from rfl, hd.deriv,
      one_mul, norm_mul, Real.norm_eq_abs r, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (hC _) hr.le).trans hsmall.le
  · intro t ht
    apply hz
    rwa [abs_mul, abs_of_pos hr, ← div_lt_iff₀ hr]

theorem window_eventually {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {p : ℝ → Prop}
    (hp : ∀ᶠ t in l, p t) (R : ℝ) : ∀ᶠ c in l, ∀ t, |t-c| ≤ R → p t := by
  rcases hl with rfl | rfl
  · obtain ⟨x,hx⟩ := eventually_atTop.1 hp
    filter_upwards [eventually_ge_atTop (x+R)] with c hc t ht
    exact hx t (by linarith [(abs_le.mp ht).1])
  · obtain ⟨x,hx⟩ := eventually_atBot.1 hp
    filter_upwards [eventually_le_atBot (x-R)] with c hc t ht
    exact hx t (by linarith [(abs_le.mp ht).2])

theorem cutoff_support {f : ℝ → ℝ} {R c : ℝ} (hf : ∀ t, R < |t-c| → f t = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall c R) fun t ht => hf t
    (lt_of_not_ge fun h => ht (by rwa [Metric.mem_closedBall, Real.dist_eq]))

end Shock.Fredholm
