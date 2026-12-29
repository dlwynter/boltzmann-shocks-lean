import Shock.Fredholm.Flight
import Shock.Fredholm.Frequency

/-! Free translation on the full weighted C₀ space. Its Bochner integral
gives the full-line free resolvent with unit collision frequency in the
weighted variables. -/
noncomputable section
open Filter Topology Set MeasureTheory Real
open scoped ZeroAtInfty
namespace Shock.Fredholm
open HardSpheres (V E axial)
set_option backward.isDefEq.respectTransparency false

def coord (v : V) : Velocity →L[ℝ] ℝ :=
  eval (Y := ℝ) v

def observe (x : ℝ) (v : V) : KineticPath →L[ℝ] ℝ :=
  (coord v).comp (eval (Y := Velocity) x)

lemma coord_le (f : Velocity) (v : V) : ‖coord v f‖ ≤ ‖f‖ := point_le f.val v

lemma coord_norm_le {f : Velocity} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ v, ‖coord v f‖ ≤ b) : ‖f‖ ≤ b :=
  sup_le (f := f.val) hb hf

lemma coord_ext {f g : Velocity} (h : ∀ v, coord v f = coord v g) : f = g :=
  (ZeroAtInftyContinuousMap.ext h)

lemma drift_mul (v : V) (t : ℝ) : |drift v * t| ≤ |t| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (drift_bound v)

def streamSlice (g : KineticPath) (t x : ℝ) : Velocity :=
  ⟨⟨fun v => (g (x+drift v*t)).val v, by
    apply eval_cont _ continuous_id
    exact Weighted.continuous_val.comp (g.continuous.comp (by fun_prop))⟩, by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hk := (isCompact_Icc (a := x-|t|) (b := x+|t|)).image
      (Weighted.continuous_val.comp g.continuous)
    filter_upwards [uniform_tail hk hε] with v hv
    rw [dist_zero_right]
    have hl := abs_le.mp (drift_mul v t)
    exact hv _ ⟨x + drift v*t, ⟨by linarith [hl.1], by linarith [hl.2]⟩, rfl⟩⟩

lemma vel_dist (x y : Velocity) : dist x y = ‖x - y‖ := dist_eq_norm x y
lemma vel_dist_zero (x : Velocity) : dist x 0 = ‖x‖ := dist_zero_right x

lemma slice_dist {g : KineticPath} {x y t s δ ε : ℝ} (hε : 0 < ε)
    (hg : ∀ ⦃a b : ℝ⦄, dist a b < δ → dist (g a) (g b) < ε)
    (hd : dist x y + dist t s < δ) :
    dist (streamSlice g t x) (streamSlice g s y) ≤ ε := by
  rw [vel_dist]
  apply coord_norm_le hε.le
  intro v
  have hv : dist (x + drift v*t) (y + drift v*s) < δ := by
    rw [Real.dist_eq, add_sub_add_comm,← mul_sub]
    rw [Real.dist_eq,Real.dist_eq] at hd
    exact ((abs_add_le _ _).trans (add_le_add le_rfl (drift_mul v (t-s)))).trans_lt hd
  change ‖coord v (g (x + drift v*t) - g (y + drift v*s))‖ ≤ ε
  exact (coord_le _ _).trans (by rw [← vel_dist]; exact (hg hv).le)

def stream (g : KineticPath) (t : ℝ) : KineticPath :=
  ⟨⟨streamSlice g t, by
    apply (Metric.uniformContinuous_iff.mpr ?_).continuous
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous g) (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun x y h => ?_⟩
    exact (slice_dist (half_pos hε) hd (by simpa using h)).trans_lt (half_lt_self hε)⟩, by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,hK,hg⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp
      (zero_at_infty g) (ε/2) (half_pos hε))
    obtain ⟨R,hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (R+|t|))]
      with x hx
    rw [vel_dist_zero]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply coord_norm_le (half_pos hε).le
    intro v
    have hn : x+drift v*t ∉ K := by
      intro hk
      have hh := hr hk
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hh
      change R + |t| < ‖x‖ at hx
      rw [Real.norm_eq_abs] at hx
      have hb := abs_le.mp hh
      have hc := abs_le.mp (drift_mul v t)
      exact (not_le.mpr hx) (abs_le.mpr (by constructor <;> linarith))
    have h := hg hn
    change dist (g (x+drift v*t)) 0 < ε/2 at h
    rw [vel_dist_zero] at h
    exact (coord_le (g (x+drift v*t)) v).trans h.le⟩

lemma stream_cont (g : KineticPath) : Continuous (stream g) := by
  apply (Metric.uniformContinuous_iff.mpr ?_).continuous
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous g) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun s t h => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine sup_le (half_pos hε).le fun x => ?_
  change ‖streamSlice g s x - streamSlice g t x‖ ≤ ε/2
  rw [← vel_dist]
  exact slice_dist (half_pos hε) hd (by simpa using h)

lemma stream_bound (g : KineticPath) (t : ℝ) : ‖stream g t‖ ≤ ‖g‖ := by
  refine sup_le (norm_nonneg _) fun x => coord_norm_le (norm_nonneg _) fun v => ?_
  exact (coord_le (g (x+drift v*t)) v).trans (point_le g _)

def free (r : ℝ) (g : KineticPath) : KineticPath :=
  ∫ t in Iic (0:ℝ), exp t • stream g (r*t)

lemma free_bound (r : ℝ) (g : KineticPath) : ‖free r g‖ ≤ ‖g‖ :=
  past_bound (E := KineticPath) (f := fun t => stream g (r*t)) (fun t => stream_bound g _)

lemma free_apply (r : ℝ) (g : KineticPath) (x : ℝ) (v : V) :
    coord v (free r g x) = flight (drift v * r) (fun s => coord v (g s)) x := by
  change observe x v (∫ t in Iic (0:ℝ), exp t • stream g (r*t)) = _
  have hi := past_integrable (E := KineticPath) (f := fun t => stream g (r*t))
    ((stream_cont g).comp (continuous_const.mul continuous_id)) (fun t => stream_bound g _) 0
  rw [← (observe x v).integral_comp_comm hi]
  simp only [map_smul,flight,mul_assoc]
  rfl

end Shock.Fredholm
