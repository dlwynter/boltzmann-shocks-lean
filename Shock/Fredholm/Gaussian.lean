import Shock.Fredholm.Maximum
import Shock.Fredholm.Velocity
import HardSpheres.GaussianComparison

/-! Gaussian bootstrap on the entire real line. The unknown starts with
only a polynomial bound. The source may include a prescribed forcing,
which also covers the purely velocity-dependent corrector equation. -/
noncomputable section
open HardSpheres Filter Topology
open scoped BoundedContinuousFunction
namespace Shock.Fredholm

set_option backward.isDefEq.respectTransparency false

lemma weighted_gaussPoly (b : ℝ) (u : V) (C γ : ℝ) (v : V) :
    W v * gaussPoly b u C γ v = C * W v * warm8 b u v + γ := by
  unfold gaussPoly eighthProfile
  have := W_pos v
  field_simp

/-- Entire solutions with Gaussian forcing gain a Gaussian tail. The
constant may depend on the polynomial supremum of the solution. -/
theorem gaussian_bootstrap {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V)
    (h : ℝ → V → ℝ) (g : ℝ → V → ℝ) (hc : ∀ v, Continuous fun t => h t v)
    {B N : ℝ} (hB : 0 ≤ B)
    (hm : ∀ t v, W v * |h t v| ≤ B) (hg : ∀ t v, |g t v| ≤ N * warm8 b u v)
    (he : ∀ t v, HasDerivAt (fun s => axial v * h s v)
      (linearPart (maxwell8 A b u) (h t) v + g t v -
        frequency8 (maxwell8 A b u) v * h t v) t) :
    ∃ C ≥ 0, ∀ t v, |h t v| ≤ C * warm8 b u v := by
  obtain ⟨R,m,D,cmp⟩ := comparison8_exists hA hb u
  obtain ⟨L,hL,hcpt⟩ := compact_gaussian_cover hb u R
  let C := max (B*L) (32*N/m)
  have hC : 0 ≤ C := (mul_nonneg hB hL.le).trans (le_max_left _ _)
  have hCm : 32*N ≤ C*m := (div_le_iff₀ cmp.lower).mp (le_max_right _ _)
  have hw (v : V) : 0 ≤ warm8 b u v := (maxwell8_pos zero_lt_one _ _ _).le
  let q : ℝ := 31/32
  have hq : 0 ≤ q := by norm_num [q]
  have step (γ : ℝ) (hγ : 0 ≤ γ) (hp : ∀ t v, |h t v| ≤ gaussPoly b u C γ v) :
      ∀ t v, |h t v| ≤ gaussPoly b u C (q*γ) v := by
    intro x v
    rcases le_total (E v) R with hv | hv
    · refine (bound_by_eighthProfile (hm x) v).trans ?_
      refine (mul_le_mul_of_nonneg_left (hcpt v hv) hB).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw v)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hq hγ) (eighthProfile_bound v).1))
    let ν := frequency8 (maxwell8 A b u) v
    have hν : m ≤ ν := cmp.freq v
    refine maximum_principle (a := axial v) (ν := fun _ => ν)
      (g := fun t => linearPart (maxwell8 A b u) (h t) v + g t v) cmp.lower
      (fun _ => hν) (gaussPoly_nonneg hC (mul_nonneg hq hγ) b u v)
      (hc v) (fun t => bound_by_eighthProfile (hm t) v) (fun t => he t v) ?_ x
    intro t
    apply (abs_add_le _ _).trans
    apply le_of_mul_le_mul_left _ (W_pos v)
    rw [mul_add,mul_left_comm (W v) ν, weighted_gaussPoly]
    have h₁ := cmp.majorant hA hb hC hγ (hp t) hv
    have h₂ : 32*N ≤ C * ν := hCm.trans (mul_le_mul_of_nonneg_left hν hC)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (W_pos v).le (hw v))
    unfold q ν at *
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (hg t v) (W_pos v).le]
  have it (n : ℕ) : ∀ t v, |h t v| ≤ gaussPoly b u C (q^n*B) v := by
    induction n with
    | zero =>
      intro t v
      rw [pow_zero,one_mul]
      exact (bound_by_eighthProfile (hm t) v).trans
        (le_add_of_nonneg_left (mul_nonneg hC (hw v)))
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact step _ (mul_nonneg (pow_nonneg hq _) hB) ih
  refine ⟨C,hC,fun t v => ?_⟩
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq (by norm_num [q])).mul_const B).mul_const
    (eighthProfile v)
  have hl : Tendsto (fun n : ℕ => gaussPoly b u C (q^n*B) v) atTop
      (𝓝 (C * warm8 b u v)) := by
    simpa [gaussPoly] using ht.const_add (C * warm8 b u v)
  exact ge_of_tendsto hl (Eventually.of_forall (fun n => it n t v))

lemma path_bound {Y : Type*} [NormedAddCommGroup Y] (h : ℝ →ᵇ Y) :
    ∃ M ≥ 0, ∀ t, ‖h t‖ ≤ M := ⟨‖h‖, norm_nonneg h, h.norm_coe_le_norm⟩

/-- Physical statement for the polynomially weighted bounded kernel. -/
theorem maxwellian_entire_gaussian {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (u : V) (h : ℝ →ᵇ Velocity)
    (he : ∀ t v, HasDerivAt (fun s => axial v * physical (h s) v)
      (linearPart (maxwell8 A b u) (physical (h t)) v -
        frequency8 (maxwell8 A b u) v * physical (h t) v) t) :
    ∃ C ≥ 0, ∀ t v, |physical (h t) v| ≤ C * warm8 b u v := by
  obtain ⟨M,hM,hm⟩ := path_bound (Y := Velocity) h
  apply gaussian_bootstrap hA hb u (fun t => physical (h t)) (fun _ _ => 0) _
    hM (N := 0)
  · exact fun t v => (physical_bound _ _).trans (hm t)
  · simp
  · simpa using he
  · intro v
    exact (eval_cont (Weighted.continuous_val.comp h.continuous) continuous_const).div_const _

end Shock.Fredholm
