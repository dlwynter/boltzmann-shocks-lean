import Shock.Extraction
import HardSpheres.Quadratic

noncomputable section
open Filter Topology Set MeasureTheory HardSpheres
open OAI.BoltzmannNonuniqueness
namespace Shock

def qBound (B : ℝ) := B * (2 + gainFluxConstant) * B * velocityMass

theorem Q_bound (B : ℝ) (g : Y) (hg : ∀ w, W w * |phys g w| ≤ B) (v : V) :
    W v * |velocityQ (phys g) v| ≤ qBound B * (1 + ‖v‖) := by
  have hm := (phys_continuous g).measurable
  have hB := (mul_nonneg (W_pos _).le (abs_nonneg _)).trans (hg v)
  have he (w) := And.intro (abs_nonneg (phys g w)) (hg w)
  have hv := frequency_sixth (integrable_frequency8 hm.abs he) (fun w => (he w).1)
    (sixth_le_eighth he) v
  have := gainFluxConstant_pos
  exact (signed_velocityQ_bound hB hm hg v).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B * (2 + gainFluxConstant))).trans_eq
      (by unfold qBound; ring))

theorem measurable_path_Q (F : Path) :
    Measurable (fun p : ℝ × V => velocityQ (phys (F p.1)) p.2) := by
  let : SFinite pairVol := by unfold pairVol; infer_instance
  have hf : Continuous (fun p : ℝ × V => phys (F p.1) p.2) := (fields F).continuous
  apply Measurable.sub
  · apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (ν := pairVol) (f := fun p : (ℝ × V) × V × S => gainTerm (phys (F p.1.1)) p.1.2 p.2)
    unfold gainTerm rate collisionKernel scatterLeft scatterRight normalComponent
    apply Continuous.stronglyMeasurable
    have he : ∀ (x : (ℝ × V) × V × S → ℝ) (v : (ℝ × V) × V × S → V),
        Continuous x → Continuous v → Continuous (fun p => phys (F (x p)) (v p)) :=
      fun _ _ hx hv => hf.comp (hx.prodMk hv)
    exact (Continuous.mul (Continuous.mul (by fun_prop) (he _ _ (by fun_prop) (by fun_prop)))
      (he _ _ (by fun_prop) (by fun_prop)))
  · apply hf.measurable.mul
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (ν := volume) (f := fun p : (ℝ × V) × V => ‖p.1.2-p.2‖ * phys (F p.1.1) p.2)
    exact (Continuous.mul (by fun_prop)
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).stronglyMeasurable

variable {G : Path} {F : ℕ → Path}

theorem LocalLimit.equation (hl : LocalLimit F G) (hf : ∀ n, Equation (F n))
    {B : ℝ} (hb : ∀ n x v, W v * |phys (F n x) v| ≤ B) : Equation G where
  grazing x v hv := tendsto_nhds_unique
    (((continuous_Q v).tendsto _).comp (hl.point x))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).grazing x v hv).symm))
  balance x y hxy v := by
    have he := ((((phys_continuous_left v).tendsto _).comp (hl.point y)).sub
      (((phys_continuous_left v).tendsto _).comp (hl.point x))).const_mul (axial v)
    apply tendsto_nhds_unique he
    change Tendsto (fun n => axial v * (phys (F n y) v - phys (F n x) v)) _ _
    simp_rw [fun n => (hf n).balance x y hxy v]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => qBound B * (1+‖v‖))
    · exact Eventually.of_forall fun n => ((continuous_Q v).comp (F n).continuous).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun z _ => by
        rw [Real.norm_eq_abs]
        exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_W v)).trans
          (Q_bound B (F n z) (hb n z) v)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun z _ => ((continuous_Q v).tendsto _).comp (hl.point z)

theorem LocalLimit.nonnegative (hl : LocalLimit F G) (hf : ∀ n, Nonnegative (F n)) :
    Nonnegative G :=
  fun x v => ge_of_tendsto' (((phys_continuous_left v).tendsto _).comp (hl.point x))
    (fun n => hf n x v)

/-- Unclassified limits keep the actual equation, even on the grazing plane. -/
theorem extract_solutions {M : ℝ} (hB : UniformWeight8 M) (ht : CommonTails M)
    (he : UniformHolder M) {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc 1 M)
    (hf : ∀ n, Profile (m n) (F n)) (a : ℕ → ℝ) :
    ∃ (i : ℕ → ℕ) (b : ℝ) (G : Path), StrictMono i ∧ b ∈ Icc 1 M ∧
      Tendsto (m ∘ i) atTop (𝓝 b) ∧
      LocalLimit (fun n => translate (F (i n)) (a (i n))) G ∧ Equation G ∧ Nonnegative G := by
  obtain ⟨b,hb,j,hj,hb'⟩ := isCompact_Icc.tendsto_subseq hm
  have hp (n : ℕ) := (hf (j n)).translate (a (j n))
  obtain ⟨i,G,hi,hl⟩ := extract_paths hB ht he (fun n => hm (j n)) hp
  refine ⟨j ∘ i,b,G,hj.comp hi,hb,hb'.comp hi.tendsto_atTop,hl,?_,
    hl.nonnegative fun n => (hp (i n)).nonneg⟩
  obtain ⟨B,_,h⟩ := hB
  apply hl.equation (B := B) (fun n => (hp (i n)).toEquation)
  intro n x v
  have hf' := hp (i n)
  simpa only [Function.comp_apply,abs_of_nonneg (hf'.nonneg x v)] using
    h _ (hm _) _ hf' x v

end Shock
