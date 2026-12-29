import Shock.Fredholm.CompactGraph
import Shock.Fredholm.RegularChart
import Shock.Fredholm.Scheffe

/-! Small increments on the graph unit ball. No velocity modulus is assumed. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory Set
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

abbrev UnitPair := graphBall (Y := Velocity) (Z := Velocity) transport
abbrev UnitGraph (h : ℕ → KineticDomain) := ∀ n, UnitPair (h n)

theorem graph_unit_le {h : KineticDomain} (hh : UnitPair h) (t : ℝ) :
    ‖position h t‖ ≤ 1 := (point_le (position h) t).trans hh.1

lemma path_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f k : ℝ → Y) (hd : ∀ t, HasDerivAt f (k t) t) (hb : ∀ t, ‖k t‖ ≤ 1) (x y : ℝ) :
    ‖f x - f y‖ ≤ ‖x-y‖ := by
  simpa only [one_mul] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ y) (mem_univ x)

theorem transport_variation {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => transport (position (h n) (x n)) - transport (position (h n) y))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm (E := Velocity) (f := fun n => transport (position (h n) (x n)) - transport (position (h n) y)) ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  intro n
  exact path_lip (Y := Velocity) (fun t => transport (position (h n) t)) (derivative (h n))
    (h n).property (fun t => (point_le _ t).trans (hh n).2) _ _

theorem graph_variation {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y)) {w : V} (hw : drift w ≠ 0) :
    Tendsto (fun n => (position (h n) (x n)).val w - (position (h n) y).val w) atTop (𝓝 0) := by
  have ht := ((coord w).continuous.tendsto 0).comp (transport_variation hh hx)
  rw [map_zero] at ht
  have hs := ht.div_const (drift w)
  rw [zero_div] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  change (drift w * (position (h n) (x n)).val w - drift w * (position (h n) y).val w) /
    drift w = _
  rw [← mul_sub,mul_div_cancel_left₀ _ hw]

lemma product_variation {a b u v : ℕ → ℝ}
    (ha : Tendsto (fun n => a n - b n) atTop (𝓝 0))
    (hu : Tendsto (fun n => u n - v n) atTop (𝓝 0))
    {C D : ℝ} (hb : ∀ n, ‖b n‖ ≤ C) (hU : ∀ n, ‖u n‖ ≤ D) :
    Tendsto (fun n => a n * u n - b n * v n) atTop (𝓝 0) := by
  have h₁ := ha.zero_mul_isBoundedUnder_le (g := u) ⟨D,eventually_map.mpr (Eventually.of_forall hU)⟩
  have h₂ := hu.zero_mul_isBoundedUnder_le (g := b) ⟨C,eventually_map.mpr (Eventually.of_forall hb)⟩
  rw [← add_zero (0:ℝ)]
  refine (h₁.add h₂).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

lemma eval_variation {F : BVelocity} {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => (F (x n)).val (v n)) atTop (𝓝 ((F y).val w)) := by
  have hc : Continuous fun z : ℝ × V => (F z.1).val z.2 :=
    eval_cont (Weighted.continuous_val.comp (F.continuous.comp continuous_fst)) continuous_snd
  exact (hc.tendsto _).comp (hx.prodMk_nhds hv)

def gainTest (f h : Velocity) (v : V) (p : ChartParameters) :=
  h.val p.1 * f.val (chartChildPair v p).2

lemma gainTest_meas (f h : Velocity) (v : V) : Measurable (gainTest f h v) :=
  (h.val.continuous.measurable.comp measurable_fst).mul
    (f.val.continuous.measurable.comp (measurable_chartChildPair v).snd)

lemma gainTest_le (F : BVelocity) (x : ℝ) (h : KineticDomain) (hh : UnitPair h)
    (v : V) (p : ChartParameters) : ‖gainTest (F x) (position h x) v p‖ ≤ ‖F‖ := by
  apply (norm_mul_le _ _).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) ((coord_le _ _).trans (graph_unit_le hh x))).trans
    ((coord_le _ _).trans (F.norm_coe_le_norm x))

theorem gain_variation (F : BVelocity) {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n =>
      (∫ p, linearGainTerm (physical (F (x n))) (physical (position (h n) (x n))) (v n) p ∂pairVol) -
      (∫ p, linearGainTerm (physical (F y)) (physical (position (h n) y)) w p ∂pairVol))
      atTop (𝓝 0) := by
  have hs := scheffe (μ := volume) (fun n => kernel_integrable (v n)) (kernel_integrable w)
    (fun n => kernel_nn (v n)) (kernel_nn w)
    (by filter_upwards [regular_chart w] with p hp; exact (kernel_cont hp.2).tendsto.comp hv)
    ((kernel_integral_cont.tendsto w).comp hv)
  have ht := moving_integral (fun n => kernel_integrable (v n)) (kernel_integrable w) hs
    (fun n => gainTest_meas (F (x n)) (position (h n) (x n)) (v n))
    (fun n => gainTest_meas (F y) (position (h n) y) w)
    (fun n => gainTest_le F (x n) (h n) (hh n) (v n))
    (fun n => gainTest_le F y (h n) (hh n) w)
  have he := ht (by
    filter_upwards [regular_chart w] with p hp
    have hc := eval_variation (F := F) hx ((chart_cont hp.2).tendsto.comp hv)
    have hd := hc.sub (tendsto_const_nhds (x := (F y).val (chartChildPair w p).2))
    rw [sub_self] at hd
    exact product_variation (graph_variation hh hx hp.1) hd
      (fun n => (coord_le _ _).trans (graph_unit_le (hh n) y))
      (fun n => (coord_le _ _).trans (F.norm_coe_le_norm (x n))))
  simp only [mixed_chart, ← mul_sub]
  simpa only [mul_zero,gainTest] using he.const_mul 2

end Shock.Fredholm
