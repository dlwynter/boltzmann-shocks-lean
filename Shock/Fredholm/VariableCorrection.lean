import Shock.Fredholm.Collective

/-! Spatially varying compact velocity corrections applied to the transported input. -/
noncomputable section
open HardSpheres Set Metric Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

abbrev afterA := onTransport (X := Velocity) transport
def correctionField (C : KineticField) := onPaths (X := VelocityOp) (Z := VelocityOp) afterA C
def correctedField (F : BVelocity) (C : KineticField) := fieldOf F (correctionField C)
def correctedHigh (R : ℝ) (F : BVelocity) (C : KineticField) := compareField R F (correctionField C)

lemma factor_compact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a C : Endomorphism X) (hc : IsCompactOperator C) :
    IsCompact (closure ((onTransport a C) '' closedBall 0 1)) :=
  unit_output (onTransport a C) (hc.comp_clm a)

lemma factor_variation (C : KineticField) (hc : ∀ t, IsCompactOperator (C t))
    {h : ℕ → KineticDomain} (hh : UnitGraph h)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y))
    {v : ℕ → V} {w : V} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => coord (v n) (afterA (C (x n)) (position (h n) (x n))) -
      coord w (afterA (C y) (position (h n) y))) atTop (𝓝 0) := by
  let G (n : ℕ) := position (h n) (x n)
  have hb (n : ℕ) : ‖G n‖ ≤ 1 := graph_unit_le (hh n) (x n)
  have ht := ((afterA.continuous.comp C.continuous).tendsto y).comp hx
  have he : Tendsto (fun n => coord (v n) (afterA (C (x n)) (G n)) -
      coord (v n) (afterA (C y) (G n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    intro n
    let B : VelocityOp := afterA (C (x n)) - afterA (C y)
    change ‖coord (v n) (B (G n))‖ ≤ ‖B‖
    exact (coord_le _ _).trans ((B.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg B) (hb n)))
  have hk := factor_compact (X := Velocity) transport (C y) (hc y)
  have hu := compact_eval hk (g := fun n => afterA (C y) (G n))
    (fun n => subset_closure ⟨G n,by rw [mem_closedBall,dist_zero_right (G n)]; exact hb n,rfl⟩) hv
  let c := (coord w).comp (C y)
  have hr := (c.continuous.tendsto 0).comp (transport_variation hh hx)
  rw [map_zero] at hr
  have hs := (he.add hu).add hr
  rw [zero_add,zero_add] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [map_sub c (transport (position (h n) (x n))) (transport (position (h n) y))]
  change (_ - coord (v n) (afterA (C y) (G n))) +
    (coord (v n) (afterA (C y) (G n)) - coord w (afterA (C y) (G n))) +
    (coord w (afterA (C y) (G n)) - coord w (afterA (C y) (position (h n) y))) = _
  rw [sub_add_sub_cancel,sub_add_sub_cancel]

abbrev correctedDefect (R : ℝ) (F : BVelocity) (C : KineticField) (p : Window) :=
  defect (Y := Velocity) (Z := Velocity) transport (correctedField F C) (correctedHigh R F C) p

lemma corrected_formula (R : ℝ) (F : BVelocity) (C : KineticField)
    (p : Window) (h : KineticDomain) (x : ℝ) (v : V) :
    coord v (correctedDefect R F C p h x) =
      coord v (truncated R 0 F p h x) +
        p.f x * (1-(highCut R).φ v) * coord v (afterA (C x) (position h x)) := by
  rw [truncated_formula]
  let g := position h x
  let a := coord v (afterA (C x) g)
  let d := coord v (L (F x) g)
  let ν := coord v (lossField (F x) g)
  unfold correctedDefect
  rw [defect_apply]
  change p.f x * (a - d - (ν + (highCut R).φ v * (a-d-ν))) =
    p.f x * (1-(highCut R).φ v) * (0-d-ν) + p.f x * (1-(highCut R).φ v) * a
  ring

theorem correction_local_compact (R : ℝ) (F : BVelocity) (C : KineticField)
    (hc : ∀ t, IsCompactOperator (C t)) :
    LocalCompact (Y := Velocity) (Z := Velocity) transport (correctedField F C)
      (correctedHigh R F C) := by
  have H := compact_defects (Y := Velocity) (Z := Velocity) (W := V) transport
    (correctedField F C) (correctedHigh R F C)
    coord (fun v z => coord_le z v) (fun z S => coord_norm_le (f := z) (b := S))
    (R+1)
  refine H ?_ ?_
  · intro p h x v hx
    change coord v (correctedDefect R F C p h x) = 0
    rw [corrected_formula,truncated_support R 0 F p h x v hx,zero_add]
    by_cases he : p.f x = 0
    · rw [he,zero_mul,zero_mul]
    have ht : v ∉ closedBall (0:V) (R+1) := fun hv => hx ⟨subset_tsupport p.f he,hv⟩
    rw [mem_closedBall,dist_zero_right,not_le] at ht
    rw [highCut_one R v (ht.le.trans (norm_le_E v)),sub_self,mul_zero,zero_mul]
  intro p x y hx v w hv h hh
  have hu : UnitGraph h := hh
  have hb (n : ℕ) : ‖coord w (afterA (C y) (position (h n) y))‖ ≤ ‖afterA (C y)‖ :=
    (coord_le _ _).trans (((afterA (C y)).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg (afterA (C y))) (graph_unit_le (hu n) _)))
  have ht := scalar_variation (((p.f.continuous.tendsto y).comp hx).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (((highCut R).cont.tendsto w).comp hv)))
      (factor_variation C hc hu hx hv) hb
  have hm := (truncated_variation R 0 F p x y hx v w hv h hu).add ht
  rw [zero_add] at hm
  refine hm.congr' (Eventually.of_forall fun n => ?_)
  change _ = coord (v n) (correctedDefect R F C p (h n) (x n)) - coord w (correctedDefect R F C p (h n) y)
  rw [corrected_formula,corrected_formula,add_sub_add_comm]
  rfl

end Shock.Fredholm
