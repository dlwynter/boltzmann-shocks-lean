import Shock.Fredholm.GraphVariation

/-! The moment correction and the nonlocal loss on the graph unit ball. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory Set Metric
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma scalar_variation {u : ℕ → ℝ} {v : ℝ} (hu : Tendsto u atTop (𝓝 v))
    {a b : ℕ → ℝ} (ha : Tendsto (fun n => a n - b n) atTop (𝓝 0))
    {C : ℝ} (hb : ∀ n, ‖b n‖ ≤ C) :
    Tendsto (fun n => u n * a n - v * b n) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hu.norm.bddAbove_range
  have hs := hu.sub (tendsto_const_nhds (x := v))
  rw [sub_self] at hs
  simpa only [mul_comm] using product_variation ha hs hb (fun n => hD (mem_range_self n))

theorem frequency_variation {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => frequency8 (physical (position (h n) (x n))) (v n) -
      frequency8 (physical (position (h n) y)) w) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hv.norm.bddAbove_range
  let A (n : ℕ) (t : ℝ) (z p : V) := ‖z-p‖ * physical (position (h n) t) p
  have hi (n : ℕ) (t : ℝ) (z : V) : Integrable (A n t z) :=
    signed_integrable_frequency (physical_cont _).measurable (physical_bound _) z
  have hb (n : ℕ) (t : ℝ) (p : V) : ‖physical (position (h n) t) p‖ ≤ (W p)⁻¹ := by
    rw [physical,norm_div,Real.norm_eq_abs (W p),abs_of_pos (W_pos p),div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (W_pos p).le)
      ((coord_le _ _).trans (graph_unit_le (hh n) t))
  have ht (n : ℕ) (t : ℝ) (z p : V) {D : ℝ} (hz : ‖z‖ ≤ D) :
      ‖A n t z p‖ ≤ D * (W p)⁻¹ + ‖p‖ * (W p)⁻¹ := by
    unfold A
    rw [norm_mul,norm_norm,← add_mul]
    have hl := (norm_sub_le z p).trans (add_le_add_left hz ‖p‖)
    exact mul_le_mul hl (hb n t p) (norm_nonneg _) ((norm_nonneg _).trans hl)
  have hdom (D : ℝ) := (integrable_inv_W.const_mul D).add integrable_norm_mul_inv_W
  have hd := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure V)) (F := fun n p => A n (x n) (v n) p - A n y w p) (f := fun _ => 0)
    _ (fun n => ((hi n (x n) (v n)).sub (hi n y w)).aestronglyMeasurable)
    ((hdom B).add (hdom ‖w‖))
    (fun n => Eventually.of_forall fun p => (norm_sub_le _ _).trans
      (add_le_add (ht n (x n) (v n) p (hB (mem_range_self n))) (ht n y w p le_rfl))) (by
      filter_upwards [drift_ae] with p hp
      have hf := (graph_variation hh hx hp).div_const (W p)
      simp only [zero_div,sub_div] at hf
      exact scalar_variation (hv.sub_const p).norm hf (fun n => hb n y p))
  simp only [integral_sub (hi _ _ _) (hi _ _ _),integral_zero] at hd
  exact hd

theorem part_variation (F : BVelocity) {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n =>
      linearPart (physical (F (x n))) (physical (position (h n) (x n))) (v n) -
      linearPart (physical (F y)) (physical (position (h n) y)) w)
      atTop (𝓝 0) := by
  have hc : Tendsto (fun n => physical (F (x n)) (v n)) atTop (𝓝 (physical (F y) w)) :=
    (eval_variation (F := F) hx hv).div
      (((show Continuous W by unfold W E; fun_prop).tendsto w).comp hv) (W_pos w).ne'
  have hb (n : ℕ) : ‖frequency8 (physical (position (h n) y)) w‖ ≤ (1+‖w‖)*1*velocityMass := by
    rw [Real.norm_eq_abs]
    apply (frequency_upper _ _).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (graph_unit_le (hh n) y)
      (by positivity)) velocityMass_nonneg
  have ht := (gain_variation F hh hx hv).sub (scalar_variation hc (frequency_variation hh hx hv) hb)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [linearPart]
  ring

theorem compact_eval {K : Set Velocity} (hk : IsCompact K) {g : ℕ → Velocity}
    (hg : ∀ n, g n ∈ K) {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => (g n).val (v n) - (g n).val w) atTop (𝓝 0) := by
  have hc : Continuous (fun p : Velocity × V => p.1.val p.2) :=
    eval_cont (Weighted.continuous_val.comp continuous_fst) continuous_snd
  have hu := (hk.prod hv.isCompact_insert_range).uniformContinuousOn_of_continuous hc.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hs⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [Metric.tendsto_nhds.mp hv δ hd] with n hn
  rw [dist_zero_right,← dist_eq_norm]
  exact hs (g n,v n) ⟨hg n,Or.inr (mem_range_self n)⟩ (g n,w) ⟨hg n,mem_insert _ _⟩
    (by simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hn)

theorem flux_variation (b : Lifting) {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => (restoreFlux b (position (h n) (x n))).val (v n) -
      (restoreFlux b (position (h n) y)).val w) atTop (𝓝 0) := by
  obtain ⟨K,hk,hK⟩ := correction_compact (-b)
  have hv' := compact_eval hk (g := fun n => restoreFlux b (position (h n) (x n)))
    (fun n => by
      have he : -restoreFlux (-b) = restoreFlux b := by simp [restoreFlux]
      rw [← he]; exact hK _ (graph_unit_le (hh n) _)) hv
  let c := (coord w).comp (b.comp moments)
  have ht := (c.continuous.tendsto 0).comp (transport_variation hh hx)
  rw [map_zero] at ht
  have hu := hv'.add ht
  rw [add_zero] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [map_sub c (transport (position (h n) (x n))) (transport (position (h n) y))]
  exact sub_add_sub_cancel _ _ _

end Shock.Fredholm
