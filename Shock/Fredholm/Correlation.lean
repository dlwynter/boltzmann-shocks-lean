import Shock.Fredholm.Maximum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An entire-line Liouville argument by reflecting the spatial variable.

C(s,t) is the polar form of the transport flux and D(s,t) is the
nonnegative collision form. The reflection uses symmetry only. It
avoids extracting sequences of translated solutions. -/
noncomputable section
namespace Shock.Fredholm

lemma constant_of_zero_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (h : ∀ t, HasDerivAt f 0 t) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x y

theorem reflection_rigidity (C D : ℝ → ℝ → ℝ) {B : ℝ} (hc : ∀ s, |C s s| ≤ B)
    (hp : ∀ s, 0 ≤ D s s) (hd : ∀ s t, 2*D s t ≤ D s s + D t t)
    (h : ∀ x y a b t : ℝ, HasDerivAt (fun r => C (x+a*r) (y+b*r))
      (-(a+b) * D (x+a*t) (y+b*t)) t) (x : ℝ) : D x x = 0 := by
  have he (s t : ℝ) : C (x+s+t) (x-s+t) = C (x+t) (x+t) := by
    have hr (r : ℝ) : HasDerivAt (fun u => C (x+t+1*u) (x+t+(-1)*u)) 0 r := by
      simpa only [add_neg_cancel,neg_zero,zero_mul] using h (x+t) (x+t) 1 (-1) r
    have hh := constant_of_zero_derivative hr s 0
    convert hh using 2 <;> ring
  have hm (s : ℝ) : D (x+s) (x-s) = D x x := by
    have hi := h (x+s) (x-s) 1 1 0
    have hj := h x x 1 1 0
    simp only [one_mul,he,add_zero] at hi hj
    linarith only [hi.unique hj]
  let H := fun r : ℝ => C (x+r) (x+r) - C (x-r) (x-r) + 4 * D x x * r
  have ht : Antitone H := by
    have hi (t : ℝ) : HasDerivAt H
        (-(1+1) * D (x+t) (x+t) - -((-1)+(-1)) * D (x-t) (x-t) + 4*D x x) t := by
      have h₁ := h x x 1 1 t
      have h₂ := h x x (-1) (-1) t
      simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
      simpa [H] using! (h₁.sub h₂).add ((hasDerivAt_id' t).const_mul (4*D x x))
    exact antitone_of_hasDerivAt_nonpos hi (fun t => by
      change _ ≤ (0:ℝ)
      linarith only [hd (x+t) (x-t),hm t])
  by_contra hn
  have hx := (hp x).lt_of_ne (Ne.symm hn)
  have hb := (abs_nonneg _).trans (hc x)
  let r := (B+1) / D x x
  have hr : 0 ≤ r := by unfold r; positivity
  have hi := ht hr
  simp only [H,add_zero,sub_zero,mul_zero,sub_self] at hi
  have hh : D x x * r = B+1 := mul_div_cancel₀ _ hx.ne'
  linarith only [hi,hh,(abs_le.mp (hc (x+r))).1,(abs_le.mp (hc (x-r))).2,hb]

end Shock.Fredholm
