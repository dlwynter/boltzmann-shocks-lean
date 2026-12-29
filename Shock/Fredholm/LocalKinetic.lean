import Shock.Fredholm.LowTerms
import Shock.Fredholm.CompactGraph

/-! Compactness of the physical truncated difference on the strong streaming graph. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory Set Metric
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def lowPart (b : Lifting) (f : Velocity) : VelocityOp := coefficient b f - lossField f

lemma low_formula (b : Lifting) (f g : Velocity) (v : V) :
    coord v (lowPart b f g) = (restoreFlux b g).val v -
      load v * linearPart (physical f) (physical g) v := by
  have he := source_L f g v
  rw [← lossField_apply,source,source] at he
  have hp := (load_pos v).ne'
  field_simp at he
  change (restoreFlux b g).val v - (L f g).val v - (lossField f g).val v = _
  linarith

lemma part_bound (f g : Velocity) (hg : ‖g‖ ≤ 1) (v : V) :
    ‖linearPart (physical f) (physical g) v‖ ≤ ‖(L f + lossField f : VelocityOp)‖ / load v := by
  let A : VelocityOp := L f + lossField f
  have he : source (A g) v = linearPart (physical f) (physical g) v := by
    change source (L f g + lossField f g) v = _
    rw [source_add,source_L,lossField_apply,sub_add_cancel]
  rw [← he, le_div_iff₀ (load_pos _),mul_comm,Real.norm_eq_abs,source_eq]
  exact (coord_le _ _).trans ((A.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg A) hg))

theorem low_variation (b : Lifting) (F : BVelocity) {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => coord (v n) (lowPart b (F (x n)) (position (h n) (x n))) -
      coord w (lowPart b (F y) (position (h n) y))) atTop (𝓝 0) := by
  have ht := (flux_variation b hh hx hv).sub (scalar_variation ((load_cont.tendsto w).comp hv)
    (part_variation F hh hx hv) (fun n => part_bound (F y) _ (graph_unit_le (hh n) y) w))
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [low_formula,low_formula]
  ring

abbrev highField (R : ℝ) (b : Lifting) (F : BVelocity) :=
  compareField R F (frozenOp (restoreFlux b))

abbrev truncated (R : ℝ) (b : Lifting) (F : BVelocity) (p : Window) :=
  defect (Y := Velocity) (Z := Velocity) transport (shockField b F) (highField R b F) p

lemma truncated_formula (R : ℝ) (b : Lifting) (F : BVelocity) (p : Window)
    (h : KineticDomain) (x : ℝ) (w : V) :
    coord w (truncated R b F p h x) =
      p.f x * (1 - (highCut R).φ w) * coord w (lowPart b (F x) (position h x)) := by
  unfold truncated
  rw [defect_apply]
  let g := position h x
  change p.f x * (coord w (coefficient b (F x) g) -
    (coord w (lossField (F x) g) + (highCut R).φ w * (coord w (coefficient b (F x) g) -
      coord w (lossField (F x) g)))) =
    _ * (coord w (coefficient b (F x) g) - coord w (lossField (F x) g))
  ring

lemma truncated_support (R : ℝ) (b : Lifting) (F : BVelocity) (p : Window)
    (h : KineticDomain) (x : ℝ) (v : V)
    (hx : (x,v) ∉ tsupport p.f ×ˢ closedBall (0:V) (R+1)) :
    coord v (truncated R b F p h x) = 0 := by
  rw [truncated_formula]
  by_cases he : p.f x = 0
  · rw [he,zero_mul,zero_mul]
  have ht : v ∉ closedBall (0:V) (R+1) := fun hv => hx ⟨subset_tsupport p.f he,hv⟩
  rw [mem_closedBall,dist_zero_right,not_le] at ht
  rw [highCut_one R v (ht.le.trans (norm_le_E v)),sub_self,mul_zero,zero_mul]

lemma truncated_variation (R : ℝ) (b : Lifting) (F : BVelocity) (p : Window)
    (x : ℕ → ℝ) (y : ℝ) (hx : Tendsto x atTop (𝓝 y))
    (v : ℕ → V) (w : V) (hv : Tendsto v atTop (𝓝 w))
    (h : ℕ → KineticDomain) (hm : UnitGraph h) :
    Tendsto (fun n => coord (v n) (truncated R b F p (h n) (x n)) -
      coord w (truncated R b F p (h n) y)) atTop (𝓝 0) := by
  have hb (n : ℕ) : ‖coord w (lowPart b (F y) (position (h n) y))‖ ≤ ‖lowPart b (F y)‖ :=
    (coord_le _ _).trans (((lowPart b (F y)).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg (lowPart b (F y))) (graph_unit_le (hm n) _)))
  simp only [truncated_formula]
  exact scalar_variation (((p.f.continuous.tendsto y).comp hx).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (((highCut R).cont.tendsto w).comp hv)))
      (low_variation b F hm hx hv) hb

theorem kinetic_local_compact (R : ℝ) (b : Lifting) (F : BVelocity) :
    LocalCompact (Y := Velocity) (Z := Velocity) transport (shockField b F) (highField R b F) := by
  have H := compact_defects (Y := Velocity) (Z := Velocity) (W := V) transport
    (shockField b F) (highField R b F)
    coord (fun v z => coord_le z v) (fun z C => coord_norm_le (f := z) (b := C))
    (R+1)
  refine H ?_ ?_
  · intro p h x w hx
    exact truncated_support R b F p h x w hx
  intro p x y hx v w hv h hh
  exact truncated_variation R b F p x y hx v w hv h hh

end Shock.Fredholm
