import Shock.Gevrey.Derivatives

/-!
# The quadratic estimate for normalized derivatives

Apply the bilinear Leibniz bound to the increment twice. Both endpoint
terms vanish. The factorials in the normalization cancel the binomial
coefficients exactly and only one factor of the spatial weight is needed.
-/

noncomputable section
open SpatialRegularity
open scoped ContDiff
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def quadraticSum (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 n, D j * D (n-j)

lemma quadraticSum_nonneg {D : ℕ → ℝ} (hD : ∀ j, 0 ≤ D j) (n : ℕ) :
    0 ≤ quadraticSum D n :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hD j) (hD (n-j))

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma increment_bound (B : X →L[ℝ] X →L[ℝ] X) {F : ℝ → X}
    (hs : ContDiff ℝ ∞ F) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun y => B (F y - F x) (F y - F x)) x‖ ≤
      ‖B‖ * ∑ j ∈ Finset.Ico 1 n,
        (n.choose j : ℝ) * ‖iteratedDeriv j F x‖ * ‖iteratedDeriv (n-j) F x‖ := by
  let H := fun y => F y - F x
  have hH : ContDiff ℝ ∞ H := hs.sub contDiff_const
  have hb := B.norm_iteratedFDeriv_le_of_bilinear hH hH x (n := n) (by simp)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  refine hb.trans_eq (congrArg (‖B‖ * ·) ?_)
  have hi : Finset.Ico 1 n ⊆ Finset.range (n+1) := by
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans n.lt_succ_self)
  rw [← Finset.sum_subset hi]
  · apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
    rw [show iteratedDeriv j H x = _ from inc_iter hs hj₁ x,
      show iteratedDeriv (n-j) H x = _ from inc_iter hs (Nat.sub_pos_of_lt hj₂) x]
  intro j hj hj'
  have h : j = 0 ∨ j = n := by
    simp only [Finset.mem_range, Finset.mem_Ico] at hj hj'
    omega
  rcases h with rfl|rfl <;> simp [H]

private lemma normalized_product {ε w d e : ℝ} (he : 0 < ε) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {F : ℝ → X} {n j : ℕ} {x : ℝ} (hj : j ≤ n)
    (hd : ‖u ε F j x‖ ≤ d*w) (hh : ‖u ε F (n-j) x‖ ≤ e*w) :
    (n.choose j : ℝ) * ‖iteratedDeriv j F x‖ * ‖iteratedDeriv (n-j) F x‖ ≤
      (ε * denom ε n) * (d*e*w) := by
  have h₁ := denom_pos he j
  have h₂ := denom_pos he (n-j)
  rw [recover he F j,recover he F (n-j),norm_smul,norm_smul,Real.norm_of_nonneg h₁.le,
    Real.norm_of_nonneg h₂.le,← denom_split ε hj]
  have hde : 0 ≤ (d*w)*(e*w) := mul_nonneg ((norm_nonneg _).trans hd) ((norm_nonneg _).trans hh)
  calc
    _ ≤ (n.choose j : ℝ) * (denom ε j * (d*w)) * (denom ε (n-j) * (e*w)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd h₁.le)
        (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left hh h₂.le) (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h₁.le ((norm_nonneg _).trans hd)))
    _ = (n.choose j : ℝ) * denom ε j * denom ε (n-j) * ((d*w)*(e*w)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases h : w = 0
      · simp [h]
      have h' : 0 ≤ d*e*w := nonneg_of_mul_nonneg_left
        (show 0 ≤ d*e*w*w by linarith only [hde]) (lt_of_le_of_ne hw (Ne.symm h))
      exact (show (d*w)*(e*w) = d*e*w*w by ring).le.trans (mul_le_of_le_one_right h' hw')

end

/-- Polarization with diagonal exactly equal to the collision operator. -/
def q : Velocity →L[ℝ] Velocity →L[ℝ] Velocity := (1/2:ℝ) • L

lemma q_diag (g : Velocity) : q g g = collision g :=
  (diagonal_half (X := Velocity) L collision L_diag g).symm

/-- Quadratic estimate (2), valid also with a weight in [0,1]. -/
theorem quadratic {ε w : ℝ} (he : 0 < ε) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {F : ℝ → Velocity} (hs : ContDiff ℝ ∞ F) {n : ℕ} {x : ℝ} {D : ℕ → ℝ}
    (h : ∀ j, 0 < j → j < n → ‖u ε F j x‖ ≤ D j * w) :
    ‖remQ ε F n x‖ ≤ ‖q‖ * quadraticSum D n * w := by
  have hp := mul_pos he (denom_pos he n)
  have hb := increment_bound (X := Velocity) q hs n x
  simp_rw [q_diag] at hb
  rw [remQ,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  refine hb.trans ?_
  rw [show ε * denom ε n * (‖q‖ * quadraticSum D n * w) =
    ‖q‖ * (ε * denom ε n * (quadraticSum D n * w)) by ring]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg q)
  rw [quadraticSum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  exact normalized_product he hw hw' hj₂.le (h j hj₁ hj₂) (h (n-j) (by omega) (by omega))

end Shock.Fredholm.Gevrey
