import Shock.Plain
import Shock.Equation

/-! The weighted sup conditions on plain functions give exactly the stored
continuous velocity functions and the norm topology on the full space. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ZeroAtInfty
namespace HardSphereShock

def WeightedC0.pack {g : V → ℝ} (h : WeightedC0 g) : Shock.Y :=
  { toFun := fun v => W v * g v
    continuous_toFun := (show Continuous W by unfold W E; fun_prop).mul h.1
    zero_at_infty' := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨R,_,hR⟩ := h.2 _ (half_pos hε)
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with v hv
      rw [dist_zero_right,Real.norm_eq_abs,abs_mul,
        abs_of_pos (show 0 < W v from HardSpheres.W_pos v)]
      exact (hR v hv).trans_lt (half_lt_self hε) }

@[simp] theorem WeightedC0.unpack {g : V → ℝ} (h : WeightedC0 g) :
    Shock.phys h.pack = g := by
  funext v
  exact mul_div_cancel_left₀ _ (HardSpheres.W_pos v).ne'

theorem weighted_phys (g : Shock.Y) : WeightedC0 (Shock.phys g) := by
  refine ⟨Shock.phys_continuous g,fun ε hε => ?_⟩
  have ht : {v : V | dist (g.val v) 0 < ε} ∈ cocompact V :=
    Metric.tendsto_nhds.mp (zero_at_infty g.val) _ hε
  obtain ⟨r,hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0:V)).mp ht
  refine ⟨|r|+1,by positivity,fun v hv => ?_⟩
  have h : dist (g.val v) 0 < ε := hr (show v ∈ (Metric.closedBall (0:V) r)ᶜ by
    simp only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right]
    linarith [le_abs_self r])
  rw [dist_zero_right,Real.norm_eq_abs] at h
  exact (Shock.weighted_abs g v).trans_le h.le

theorem close_iff (g h : Shock.Y) (ε : ℝ) :
    WClose (Shock.phys g) (Shock.phys h) ε ↔ dist g h ≤ ε := by
  have eq (v : V) : W v * |Shock.phys g v - Shock.phys h v| = |g.val v - h.val v| := by
    rw [← Shock.phys_sub]
    exact Shock.weighted_abs (g-h) v
  unfold WClose
  simp_rw [eq]
  exact ⟨fun ht => Shock.dist_le_coord ((abs_nonneg _).trans (ht 0)) ht,
    fun ht v => (Shock.coord_dist g h v).trans ht⟩

theorem continuous_pack {F : ℝ → V → ℝ} (hw : ∀ x, WeightedC0 (F x))
    (hc : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → WClose (F y) (F x) ε) :
    Continuous (fun x => (hw x).pack) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := hc x _ (half_pos hε)
  refine ⟨δ,hδ,fun y hy => lt_of_le_of_lt ((close_iff _ _ _).mp ?_) (half_lt_self hε)⟩
  simp only [WeightedC0.unpack]
  exact hd y (by rwa [Real.dist_eq] at hy)

theorem maxwellian_eq (ρ u : ℝ) {T : ℝ} (hT : 0 < T) :
    maxwellian ρ u T = Shock.phys (Shock.maxwell ρ u T hT) := by
  funext v
  rw [Shock.maxwell,Shock.phys_gaussian]
  unfold maxwellian Shock.amplitude
  change _ * Real.exp (-(‖v - axis u‖ ^ 2) / (2*T)) =
    _ * Real.exp (-(1/(2*T)) * ‖v - axis u‖ ^ 2)
  ring_nf

theorem upstream_eq (m : ℝ) : upstreamState m = Shock.phys (Shock.left m) :=
  maxwellian_eq _ _ one_pos

theorem downstream_eq (m : ℝ) : downstreamState m = Shock.phys (Shock.right m) :=
  maxwellian_eq _ _ (Shock.temperature_pos m)

end HardSphereShock
