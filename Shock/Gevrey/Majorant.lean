import Shock.Gevrey.Quadratic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# A geometric majorant after factorial normalization

For n ≥ 1 use Dₙ = α βⁿ⁻¹ Cat(n-1). The convolution at n+2 has the
same Catalan factor as Dₙ₊₂. Choosing β once absorbs both the linear and
quadratic terms, without any loss in the Gevrey index.
-/

noncomputable section
namespace Shock.Fredholm.Gevrey

private def major (d α β : ℝ) : ℕ → ℝ
  | 0 => d
  | n+1 => α * β^n * catalan n

private lemma catalan_range (n : ℕ) :
    catalan (n+1) = ∑ j ∈ Finset.range (n+1), catalan j * catalan (n-j) := by
  rw [catalan_succ',Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => catalan i * catalan j) n]

private lemma catalan_step (n : ℕ) : catalan n ≤ catalan (n+1) := by
  rw [catalan_range]
  have h := Finset.single_le_sum (f := fun j => catalan j * catalan (n-j))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos n))
  simpa using h

private lemma convolution (d α β : ℝ) (n : ℕ) :
    quadraticSum (major d α β) (n+2) = α^2 * β^n * catalan (n+1) := by
  rw [quadraticSum,Finset.sum_Ico_eq_sum_range,show n+2-1 = n+1 by omega,catalan_range,
    Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show n+2-(1+j) = n-j+1 by omega,show 1+j = j+1 by omega,major,major,Nat.cast_mul]
  have hp : β^n = β^j * β^(n-j) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [hp]
  ring

/-- Factorial majorant (11). D₀ bounds the initial data, while Dₙ for
positive n bounds the nth derivative after division by εⁿ⁺¹ n!. -/
theorem factorial_majorant {d T Q : ℝ} (hd : 0 < d) (hT : 0 < T) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ D : ℕ → ℝ,
      D 0 = d ∧ (∀ n, 0 ≤ D n) ∧
      (∀ n, T * (D n + Q * quadraticSum D (n+1)) ≤ D (n+1)) ∧
      (∀ n, 0 < n → D n ≤ C * A^n) := by
  let α := T*d
  let β := max 1 (T*(1+Q*α))
  have ha : 0 < α := mul_pos hT hd
  have hb : 1 ≤ β := le_max_left _ _
  have hb' : 0 < β := one_pos.trans_le hb
  refine ⟨α,ha,4*β,by positivity,major d α β,rfl,?_,?_,?_⟩
  · rintro (_|n)
    · exact hd.le
    rw [major]
    positivity
  · rintro (_|n)
    · simp [quadraticSum,major,α]
    rw [convolution,major,major,pow_succ β n]
    have hc : (catalan n : ℝ) ≤ catalan (n+1) := Nat.cast_le.mpr (catalan_step n)
    calc
      _ ≤ T * (α*β^n*(catalan (n+1) : ℝ) +
            Q*(α^2*β^n*(catalan (n+1) : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl) hT.le
      _ = (T*(1+Q*α)) * (α*β^n*(catalan (n+1) : ℝ)) := by ring
      _ ≤ β * (α*β^n*(catalan (n+1) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · rintro (_|n) hn
    · omega
    have hc : catalan n ≤ 4^n := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
    rw [major]
    calc
      _ ≤ α * β^n * (4:ℝ)^n :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ = α * (4*β)^n := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 4*β) (Nat.le_succ n)) ha.le

end Shock.Fredholm.Gevrey
