import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Abel

/-!
Algebraic bridges used on pages 7, 11 and 15. These are candidate lemmas
for checking against the pinned Mathlib. No spectral or compactness
hypotheses are hidden in the statements.
-/

noncomputable section
namespace Shock.Fredholm

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The two parametrices constructed after absorbing the small remainders
differ by a sum of terms factoring through the compact remainders. -/
theorem parametrix_difference (B : X →L[ℝ] Z) (L R : Z →L[ℝ] X) (f : Z) :
    L f - R f = L (f - B (R f)) + (L (B (R f)) - R f) := by
  rw [map_sub]
  abel

/-- On a pointwise complementary source, a shifted solution is the
unshifted solution if its scalar projection has been shown to vanish. -/
theorem shifted_restriction {H K P : Type*}
    [AddCommGroup H] [AddCommGroup K] [AddCommGroup P]
    (B : H →+ K) (p : H →+ P) (d : P →+ K) (good : K → Prop)
    (hinv : Function.Bijective (fun x => B x + d (p x)))
    (hproject : ∀ x, good (B x + d (p x)) → p x = 0)
    (f : K) (hf : good f) :
    ∃! x, B x = f ∧ p x = 0 := by
  obtain ⟨x, hx⟩ := hinv.2 f
  change B x + d (p x) = f at hx
  have hp : p x = 0 := hproject x (by rw [hx]; exact hf)
  refine ⟨x, ⟨?_, hp⟩, ?_⟩
  · simpa only [hp, map_zero, add_zero] using hx
  · rintro y ⟨hy, hpy⟩
    apply hinv.1
    change B y + d (p y) = B x + d (p x)
    rw [hx, hpy, map_zero, add_zero, hy]

/-- Closed range transfers from I+CT to I+TC by taking a preimage. -/
theorem range_test (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) (x : X) :
    (∃ h, h + T (C h) = x) ↔ (∃ f, f + C (T f) = C x) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨C h, (map_add C h (T (C h))).symm⟩
  · rintro ⟨f, hf⟩
    have hC : C (x - T f) = f := by
      rw [map_sub, ← hf]
      abel
    refine ⟨x - T f, ?_⟩
    rw [hC]
    abel

/-- A kernel element has a representative in the range of T with
the appropriate source equation. In the application T is free flight. -/
theorem kernel_test (T : Z →L[ℝ] X) (C : X →L[ℝ] Z) (x : X) :
    x + T (C x) = 0 ↔ ∃ f, T f = x ∧ f + C (T f) = 0 := by
  constructor
  · intro hx
    have ht : T (-C x) = x := by
      rw [map_neg]
      calc
        -T (C x) = (x + T (C x)) - T (C x) := by rw [hx, zero_sub]
        _ = x := by abel
    refine ⟨-C x, ht, ?_⟩
    rw [ht]
    abel
  · rintro ⟨f, rfl, hf⟩
    simpa only [map_add, map_zero] using congrArg T hf

/-- An invertible scalar border implies surjectivity of the first row
and a bijection of its kernel with the scalar field. -/
theorem remove_border (B : X →L[ℝ] Z) (p : X →L[ℝ] ℝ)
    (hi : Function.Bijective (fun x => (B x, p x))) :
    Function.Surjective B ∧ Function.Bijective (fun x : B.ker => p x.val) := by
  constructor
  · intro z
    obtain ⟨x, hx⟩ := hi.2 (z, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  · constructor
    · intro x y hxy
      apply Subtype.ext
      apply hi.1
      exact Prod.ext ((show B x.val = 0 from x.property).trans
        (show B y.val = 0 from y.property).symm) hxy
    · intro r
      obtain ⟨x, hx⟩ := hi.2 (0, r)
      have hx0 : B x = 0 := congrArg Prod.fst hx
      exact ⟨⟨x, hx0⟩, congrArg Prod.snd hx⟩

end Shock.Fredholm
end
