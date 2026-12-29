import Shock.Fredholm.Tails
import Shock.Fredholm.Cutoff

/-! Necessity in the two-end criterion. A single localized translate suffices,
because approximate null vectors of a Fredholm map have uniformly small tails. -/
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def compactPath (f : ℝ → Y) (hf : Continuous f) (hs : HasCompactSupport f) : C₀(ℝ,Y) :=
  ⟨⟨f,hf⟩, by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hs
    exact tendsto_const_nhds.congr' hs.symm⟩

theorem localize {a D : Y →L[ℝ] Z} {u : ℝ →ᵇ Y} (hu : Entire a D u)
    {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hf : ∀ t, ‖f t‖ ≤ 1) (A : ℝ →ᵇ (Y →L[ℝ] Z)) (b : ℝ) :
    ∃ h : Domain a, ‖val a h‖ ≤ ‖u‖ ∧ (∀ t, val a h t = f t • u (t+b)) ∧
      ∀ t, line a A h t = f t • ((A t - D) (u (t+b))) + deriv f t • a (u (t+b)) := by
  let v := fun t => u (t+b)
  have hv : Continuous v := u.continuous.comp (continuous_id.add continuous_const)
  let h := compactPath (f • v) (hc.continuous.smul hv) hs.smul_right
  let k := compactPath (f • (fun t => -D (v t)) + deriv f • (fun t => a (v t)))
    ((hc.continuous.smul (D.continuous.comp hv).neg).add
      ((hc.continuous_deriv le_rfl).smul (a.continuous.comp hv)))
    (hs.smul_right.add hs.deriv.smul_right)
  have hk : (h,k) ∈ graph a := by
    intro t
    change HasDerivAt (fun s => a (f s • v s)) (f t • -D (v t) + deriv f t • a (v t)) t
    simp only [map_smul]
    have hd : HasDerivAt (fun s => a (v s)) (-D (v t)) t := by
      simpa only [one_smul,v,Function.comp_def] using
        (hu (t+b)).scomp t ((hasDerivAt_id' t).add_const b)
    exact ((hc.differentiable (by simp) t).hasDerivAt).smul hd
  refine ⟨⟨(h,k),hk⟩, sup_le (norm_nonneg _) ?_, fun _ => rfl, ?_⟩
  · intro t
    change ‖f t • u (t+b)‖ ≤ ‖u‖
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf t)).trans (u.norm_coe_le_norm _)
  · intro t
    change f t • -D (v t) + deriv f t • a (v t) + A t (f t • v t) =
      f t • ((A t - D) (v t)) + deriv f t • a (v t)
    rw [map_smul, sub_apply, smul_sub, smul_neg]
    abel

theorem localize_small {a D : Y →L[ℝ] Z} {u : ℝ →ᵇ Y} (hu : Entire a D u)
    {A : ℝ →ᵇ (Y →L[ℝ] Z)} {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)
    (hA : Tendsto A l (𝓝 D)) (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in l, ∃ h : Domain a, ‖val a h‖ ≤ ‖u‖ ∧ val a h c = u y ∧ ‖line a A h‖ < δ := by
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt hδ (‖u‖ + ‖a‖ * ‖u‖)
  obtain ⟨R,_,hf⟩ := exists_slow_cutoff hη
  have ha : ∀ᶠ t in l, ‖A t - D‖ < η :=
    (hA.sub_const D).norm.eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [window_eventually hl ha R] with c hclose
  obtain ⟨f,hc,hfc,hf1,hdf,hfz⟩ := hf c
  obtain ⟨h,hh,he,hg⟩ := localize hu hc (cutoff_support hfz) hf1 A (y-c)
  refine ⟨h,hh,by rw [he,hfc,one_smul,add_sub_cancel], lt_of_le_of_lt (sup_le (by positivity) ?_) hsmall⟩
  intro t
  rw [hg]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, mul_comm ‖u‖ η, mul_comm (‖a‖ * ‖u‖) η]
  apply add_le_add
  · rcases le_or_gt |t-c| R with ht | ht
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf1 _)).trans
        (((A t-D).le_of_opNorm_le (hclose t ht).le _).trans
          (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) hη.le))
    · rw [hfz _ ht, zero_smul, norm_zero]
      positivity
  · rw [norm_smul]
    exact mul_le_mul (hdf _) ((a.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _))) (norm_nonneg _) hη.le

variable [CompleteSpace Y] [CompleteSpace Z]

/-- Any bounded null solution of either asymptotic equation obstructs Fredholmness.
No assumptions on the collision operator beyond operator-norm convergence at that end. -/
theorem entire_eq_zero_of_fredholm {a D : Y →L[ℝ] Z} {A : ℝ →ᵇ (Y →L[ℝ] Z)}
    {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) (hA : Tendsto A l (𝓝 D))
    (hB : (line a A).IsFredholm) {u : ℝ →ᵇ Y} (hu : Entire a D u) : u = 0 := by
  have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  have hle : l ≤ cocompact ℝ := by
    rcases hl with rfl | rfl
    · exact atTop_le_cocompact
    · exact atBot_le_cocompact
  apply BoundedContinuousFunction.ext
  intro y
  change u y = 0
  by_contra hy
  obtain ⟨δ,hδ,ht⟩ := fredholm_tail (val a) (val_le a) hB ‖u‖ (norm_pos_iff.mpr hy)
  obtain ⟨c,hc,h,hv,he,hs⟩ := ((ht.filter_mono hle).and (localize_small hu hl hA y hδ)).exists
  exact (lt_irrefl ‖u y‖) (he ▸ hc h hv hs)

end Shock.Fredholm
