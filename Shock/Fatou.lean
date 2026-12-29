import Shock.Production

/-! Lower semicontinuity from positive regularizations, with infinite
cost on both punctured axes. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open scoped ENNReal
namespace Shock

private theorem boundary_cost {a b : ℕ → ℝ} {s : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 s)) (hs : 0 < s)
    (hp : ∀ n, 0 < a n) :
    Tendsto (fun n => (b n-a n)*(Real.log (b n) - Real.log (a n))) atTop atTop := by
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,Eventually.of_forall hp⟩
  apply Tendsto.pos_mul_atTop (sub_pos.mpr hs) (hb.sub ha)
  simp_rw [sub_eq_add_neg]
  exact (hb.log hs.ne').add_atTop (tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp ht))

theorem relative_limit {a b : ℕ → ℝ} {r s : ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 s))
    (hp : ∀ n, 0 < a n) (hq : ∀ n, 0 < b n) :
    relativeCost r s ≤ liminf (fun n => relativeCost (a n) (b n)) atTop := by
  have hr := ge_of_tendsto' ha fun n => (hp n).le
  have hs := ge_of_tendsto' hb fun n => (hq n).le
  simp_rw [fun n => (relative_positive (hp n) (hq n)).1]
  rcases hr.eq_or_lt with er|er
  · subst r
    rcases hs.eq_or_lt with es|es
    · simp [← es,relativeCost]
    have ht := ENNReal.tendsto_ofReal_atTop.comp (boundary_cost ha hb es hp)
    exact le_top.trans_eq ht.liminf_eq.symm
  rcases hs.eq_or_lt with es|es
  · subst s
    have ht := ENNReal.tendsto_ofReal_atTop.comp (boundary_cost hb ha er hq)
    have he (n) : (b n-a n)*(Real.log (b n)-Real.log (a n)) =
        (a n-b n)*(Real.log (a n)-Real.log (b n)) := by ring
    simp_rw [he]
    exact le_top.trans_eq ht.liminf_eq.symm
  rw [(relative_positive er es).1]
  exact (ENNReal.tendsto_ofReal ((hb.sub ha).mul ((hb.log es.ne').sub
    (ha.log er.ne')))).liminf_eq.ge

theorem dissipation_fatou {g : ℕ → Y} {u : Y} (hg : Tendsto g atTop (𝓝 u))
    (hp : ∀ n, Positive (g n)) :
    Shock.dissipation u ≤ liminf (fun n => Shock.dissipation (g n)) atTop := by
  simp_rw [dissipation_space]
  have hm (n) : Measurable (prodSpace (g n)) := production_meas continuous_const
    (by fun_prop) (by fun_prop)
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le' (fun n => (hm n).aemeasurable))
  rintro ⟨⟨x,v,w⟩,p⟩
  let a (f : Y) := phys f v * phys f w
  let b (f : Y) := phys f (OAI.BoltzmannNonuniqueness.scatterLeft v w p) *
    phys f (OAI.BoltzmannNonuniqueness.scatterRight v w p)
  let c := ENNReal.ofReal (rate v (w,p) / 4)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  let d (n : ℕ) := relativeCost (a (g n)) (b (g n))
  have hd : relativeCost (a u) (b u) ≤ liminf d atTop :=
    relative_limit ((ha.tendsto _).comp hg) ((hb.tendsto _).comp hg)
      (fun n => mul_pos (hp n _) (hp n _)) (fun n => mul_pos (hp n _) (hp n _))
  change c * relativeCost (a u) (b u) ≤ liminf (fun n => c * d n) atTop
  refine (mul_le_mul_right hd _).trans ?_
  rw [ENNReal.liminf_const_mul_of_ne_top (show c ≠ ⊤ from ENNReal.ofReal_ne_top)]

end Shock
