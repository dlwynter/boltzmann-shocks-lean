import Shock.Entropy
import Shock.Extrema

/-! Measurability of dissipation, including the extension at zero products. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped ENNReal
namespace Shock
local instance : SFinite pairVol := by unfold pairVol; infer_instance

theorem relative_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relativeCost a b = 0 ↔ a = b := by
  by_cases h : a = b
  · simp [relativeCost,h]
  by_cases hp : a*b = 0
  · simp [relativeCost,h,hp]
  have ha' := ha.lt_of_ne (left_ne_zero_of_mul hp).symm
  have hb' := hb.lt_of_ne (right_ne_zero_of_mul hp).symm
  have ht : 0 < (a-b) * Real.log (a/b) := by
    rw [Real.log_div ha'.ne' hb'.ne']
    rcases lt_or_gt_of_ne h with e|e
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr e) (sub_neg.mpr (Real.log_lt_log ha' e))
    exact mul_pos (sub_pos.mpr e) (sub_pos.mpr (Real.log_lt_log hb' e))
  simp [relativeCost,h,hp,ht.not_ge]

def production (g : Y) (v : V) (p : V × S) :=
  ENNReal.ofReal (rate v p / 4) * relativeCost (phys g v * phys g p.1)
    (phys g (scatterLeft v p.1 p.2) * phys g (scatterRight v p.1 p.2))

theorem production_meas {α : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {f : α → Y} {v : α → V} {p : α → V × S}
    (hf : Continuous f) (hv : Continuous v) (hp : Continuous p) :
    Measurable (fun a => production (f a) (v a) (p a)) := by
  have he {w : α → V} (hw : Continuous w) : Measurable (fun a => phys (f a) (w a)) :=
    (continuous_phys.comp (hf.prodMk hw)).measurable
  apply Measurable.mul (Measurable.ennreal_ofReal (by unfold rate collisionKernel normalComponent; fun_prop))
  have hA := (he hv).mul (he hp.fst)
  have hB := (he (w := fun a => scatterLeft (v a) (p a).1 (p a).2)
    (by unfold scatterLeft normalComponent; fun_prop)).mul
    (he (w := fun a => scatterRight (v a) (p a).1 (p a).2)
      (by unfold scatterRight normalComponent; fun_prop))
  exact Measurable.ite (measurableSet_eq_fun hA hB) measurable_const
    (Measurable.ite (measurableSet_eq_fun (hA.mul hB) measurable_const) measurable_const
      ((hA.sub hB).mul (hA.div hB).log).ennreal_ofReal)

theorem measurable_dissipation (F : Path) : Measurable (fun x => Shock.dissipation (F x)) := by
  apply Measurable.lintegral_prod_right
  apply Measurable.lintegral_prod_right
  exact production_meas ((F.continuous.comp continuous_fst).comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd

end Shock
