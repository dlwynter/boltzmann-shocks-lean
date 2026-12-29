import Shock.Roots
import Shock.Dissipation
import Shock.Uniform
import Shock.Passage

/-! Equality in the dissipation inequality forces an entire solution to
be constant. The extension of the cost at zero products is essential. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped ENNReal
namespace Shock
local instance : SFinite pairVol := by unfold pairVol; infer_instance

theorem balance_of_dissipation {g : Y} (hn : ∀ v, 0 ≤ phys g v)
    (hz : Shock.dissipation g = 0) : DetailedBalance (phys g) := by
  let : pairVol.IsOpenPosMeasure := by unfold pairVol sphereArea; infer_instance
  have hm : Measurable (fun v => ∫⁻ p, production g v p ∂pairVol) :=
    Measurable.lintegral_prod_right (production_meas continuous_const continuous_fst continuous_snd)
  have hs : ∀ᵐ v, ∀ w, ∀ n : S,
      phys g (scatterLeft v w n) * phys g (scatterRight v w n) = phys g v * phys g w := by
    filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with v hv
    have hp : Measurable (production g v) :=
      production_meas continuous_const continuous_const continuous_id
    have he : (fun p : V × S => phys g (scatterLeft v p.1 p.2) *
        phys g (scatterRight v p.1 p.2)) =ᵐ[pairVol] (fun p => phys g v * phys g p.1) := by
      filter_upwards [(lintegral_eq_zero_iff hp).mp hv] with p h
      rcases mul_eq_zero.mp h with he|he
      · have hr : rate v p = 0 := by linarith [ENNReal.ofReal_eq_zero.mp he,rate_nonneg v p]
        change |normalComponent v p.1 p.2| / (2 * Real.pi) = 0 at hr
        have h0 := abs_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right (by positivity))
        simp [scatterLeft,scatterRight,h0]
      exact ((relative_eq_zero (mul_nonneg (hn _) (hn _)) (mul_nonneg (hn _) (hn _))).mp he).symm
    have hall := Measure.eq_of_ae_eq he
      (by unfold scatterLeft scatterRight normalComponent; fun_prop) (by fun_prop)
    exact fun w n => congrFun hall (w,n)
  intro v w n
  have ha : (fun u => phys g (scatterLeft u w n) * phys g (scatterRight u w n)) =ᵐ[volume]
      (fun u => phys g u * phys g w) := hs.mono fun _ hu => hu w n
  exact congrFun (Measure.eq_of_ae_eq ha
    (by unfold scatterLeft scatterRight normalComponent; fun_prop) (by fun_prop)) v

variable {F : Path} {m : ℝ}

theorem EntropyInequality.zero_ae (h : EntropyInequality F)
    (he : ∀ x, entropyFlux (F x) = entropyFlux (F 0)) :
    ∀ᵐ x, Shock.dissipation (F x) = 0 := by
  have hl (n : ℕ) : ∀ᵐ x, x ∈ Icc (-((n:ℝ)+1)) (n+1) → Shock.dissipation (F x) = 0 := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    apply (lintegral_eq_zero_iff (measurable_dissipation F)).mp
    have hh := (h (-((n:ℝ)+1)) (n+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
    rw [he,he ((n:ℝ)+1),sub_self,ENNReal.ofReal_zero] at hh
    exact le_zero_iff.mp hh
  filter_upwards [ae_all_iff.mpr hl] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact hx n ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩

theorem EntropyInequality.rigid (h : EntropyInequality F) (hn : Nonnegative F)
    (hf : ∀ x, Fluxes m (F x)) (he : ∀ x, entropyFlux (F x) = entropyFlux (F 0)) :
    (∀ x, F x = left m) ∨ (∀ x, F x = right m) := by
  let D (x) := dist (F x) (left m) * dist (F x) (right m)
  have hz : D =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [h.zero_ae he] with x hx
    rcases (hf x).equilibrium (hn x) (balance_of_dissipation (hn x) hx) with hl|hr
    · simp [D,hl]
    simp [D,hr]
  have h0 := Measure.eq_of_ae_eq hz (by unfold D; fun_prop) continuous_const
  have hu (x : ℝ) : F x = left m ∨ F x = right m := by
    simpa [D,mul_eq_zero] using congrFun h0 x
  by_contra! hc
  obtain ⟨⟨x,hx⟩,y,hy⟩ := hc
  have h₁ := (hu x).resolve_left hx
  have h₂ := (hu y).resolve_right hy
  have hp := dist_pos.mpr (show right m ≠ left m from h₁ ▸ hx)
  obtain ⟨z,hz⟩ := intermediate_value_univ y x
    (F.continuous.dist (continuous_const (y := left m)))
    (show dist (right m) (left m)/2 ∈ Icc (dist (F y) (left m)) (dist (F x) (left m)) by
      rw [h₁,h₂,dist_self]; constructor <;> linarith)
  change dist (F z) (left m) = _ at hz
  rcases hu z with hl|hr
  · rw [hl,dist_self] at hz; linarith
  rw [hr] at hz
  linarith

end Shock
