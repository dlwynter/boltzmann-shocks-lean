import Shock.EntropyBalance

/-! Local entropy dissipation for arbitrary bounded nonnegative solutions.
Neither end conditions nor a global lower bound on F are used here. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open scoped ENNReal
namespace Shock

def SecondLaw := ∀ F : Path, Equation F → Nonnegative F → EntropyInequality F

theorem second_law : SecondLaw := by
  intro F hq hn a b hab
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu (x) : Tendsto (fun n => reg (ε n) (F x)) atTop (𝓝 (F x)) := (reg_tends _).comp ht
  have hU (x) := (continuous_entropyFlux.tendsto _).comp (hu x)
  have hz (G : Path) := testIntegral_zero hn G a b he ht
  let D (n) := -testIntegral (ε n) F (lifted (ε n) F) a b
  have hd : Tendsto D atTop (𝓝 (entropyFlux (F a) - entropyFlux (F b))) := by
    have hl := (((hU b).sub (hU a)).add ((hz (lifted 1 F)).sub (hz F))).neg
    rw [sub_self,add_zero,neg_sub] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    unfold D
    rw [testIntegral_expand hn (he n),mul_sub,hq.log_balance hn (he n) hab.le]
    rfl
  have hp (n) := testIntegral_prod hn (he n) a b
  refine ⟨sub_nonneg.mp (ge_of_tendsto' hd fun n => (hp n).1),?_⟩
  have hm (n) : Measurable (fun x => Shock.dissipation (reg (ε n) (F x))) :=
    measurable_dissipation (lifted (ε n) F)
  refine le_trans (lintegral_mono (fun x => dissipation_fatou (hu x)
    (fun n => reg_pos (he n) hn x))) ((lintegral_liminf_le'
      (fun n => (hm n).aemeasurable)).trans_eq ?_)
  simp_rw [fun n => (hp n).2]
  exact (ENNReal.tendsto_ofReal hd).liminf_eq

theorem Equation.entropy {F : Path} (h : Equation F) (hn : Nonnegative F) :
    EntropyInequality F := second_law F h hn

theorem Profile.entropy_bounds {F : Path} {m : ℝ} (h : Profile m F) (x : ℝ) :
    entropyFlux (right m) ≤ entropyFlux (F x) ∧ entropyFlux (F x) ≤ entropyFlux (left m) :=
  ⟨le_of_tendsto ((continuous_entropyFlux.tendsto _).comp h.downstream)
      ((eventually_ge_atTop x).mono fun _ hx => (h.toEquation.entropy h.nonneg).antitone hx),
    ge_of_tendsto ((continuous_entropyFlux.tendsto _).comp h.upstream)
      ((eventually_le_atBot x).mono fun _ hx => (h.toEquation.entropy h.nonneg).antitone hx)⟩

end Shock
