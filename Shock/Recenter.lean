import Shock.SecondLaw
import Shock.Rigidity

/-! Translating a local limit once more. A diagonal on moving intervals
returns to actual profiles, so no recurrence of a transition is assumed. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {M b : ℝ} {m : ℕ → ℝ} {F : ℕ → Path} {G : Path}

theorem LocalLimit.diagonal (hl : LocalLimit F G) (a : ℕ → ℝ) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ ∀ y : ℝ,
      Tendsto (fun n => dist (G (a n+y)) (F (i n) (a n+y))) atTop (𝓝 0) := by
  have hs (n : ℕ) : ∃ j ≥ n, ∀ x ∈ Icc (a n-n) (a n+n),
      dist (G x) (F j x) < 1 / ((n:ℝ)+1) := by
    have ht := tendstoLocallyUniformly_iff_forall_isCompact.mp hl
      (Icc (a n-n) (a n+n)) isCompact_Icc
    exact ((eventually_ge_atTop n).and
      (Metric.tendstoUniformlyOn_iff.mp ht (1/((n:ℝ)+1)) (by positivity))).exists
  choose i hi hd using hs
  refine ⟨i,tendsto_atTop_mono hi tendsto_id,fun y => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)] with n hn
  have hy : |y| ≤ (n:ℝ) := hn
  exact (hd n _ ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩).le

theorem LocalLimit.recenter (hl : LocalLimit F G) (hw : UniformWeight8 M)
    (he : UniformHolder M) (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n))
    (hb : Tendsto m atTop (𝓝 b)) (a : ℕ → ℝ) :
    ∃ (j : ℕ → ℕ) (H : Path), StrictMono j ∧ Equation H ∧ Nonnegative H ∧
      (∀ x, Fluxes b (H x)) ∧
      ∀ y, Tendsto (fun n => G (a (j n)+y)) atTop (𝓝 (H y)) := by
  obtain ⟨i,hi,hd⟩ := hl.diagonal a
  obtain ⟨j,c,H,hj,_,hc,hL,hq,hn⟩ := extract_solutions hw hw.tails he
    (fun n => hm (i n)) (fun n => hf (i n)) a
  have heq := tendsto_nhds_unique hc ((hb.comp hi).comp hj.tendsto_atTop)
  subst c
  refine ⟨j,H,hj,hq,hn,hL.fluxes (fun n => ((hf _).translate _).toSigned) hc,?_⟩
  intro y
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [((hd y).comp hj.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (hL.point y) _ (half_pos hε)] with n h₁ h₂
  exact (dist_triangle _ (F (i (j n)) (a (j n)+y)) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves _))

theorem LocalLimit.trapped (hl : LocalLimit F G) (hs : SecondLaw)
    (hf : ∀ n, Profile (m n) (F n)) (hb : Tendsto m atTop (𝓝 b)) (x : ℝ) :
    entropyFlux (right b) ≤ entropyFlux (G x) ∧ entropyFlux (G x) ≤ entropyFlux (left b) := by
  have ht := (continuous_entropyFlux.tendsto _).comp (hl.point x)
  have h (n) := (hs _ (hf n).toEquation (hf n).nonneg).antitone
  refine ⟨le_of_tendsto_of_tendsto' (((continuous_entropyFlux.comp continuous_right).tendsto _).comp hb)
    ht (fun n => ?_),le_of_tendsto_of_tendsto' ht
    (((continuous_entropyFlux.comp continuous_left).tendsto _).comp hb) (fun n => ?_)⟩
  · exact le_of_tendsto ((continuous_entropyFlux.tendsto _).comp (hf n).downstream)
      ((eventually_ge_atTop x).mono fun _ hx => h n hx)
  exact ge_of_tendsto ((continuous_entropyFlux.tendsto _).comp (hf n).upstream)
    ((eventually_le_atBot x).mono fun _ hx => h n hx)

end Shock
