import Shock.Fredholm.LowerBound

/-! A finite substitute for a periodic inverse. Three copies suffice,
provided that the auxiliary equation takes its data on a slightly
larger interval than the one used for the output. -/
noncomputable section
open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

def strip (p : Window) (b : ℝ) : Window where
  f := p.f.compContinuous ⟨fun t => t+b, by fun_prop⟩ -
    p.f.compContinuous ⟨fun t => t-b, by fun_prop⟩
  d := p.d.compContinuous ⟨fun t => t+b, by fun_prop⟩ -
    p.d.compContinuous ⟨fun t => t-b, by fun_prop⟩
  deriv t := by
    have h₁ := (p.deriv (t+b)).comp t ((hasDerivAt_id' t).add_const b)
    have h₂ := (p.deriv (t-b)).comp t ((hasDerivAt_id' t).sub_const b)
    rw [mul_one] at h₁ h₂
    exact h₁.sub h₂

structure Fold (η R : ℝ) where
  inner : Window
  outer : Window
  pos : 0 < R
  supp : HasCompactSupport inner.f
  in_le : ∀ x, ‖inner.f x‖ ≤ 2
  out_le : ∀ x, ‖outer.f x‖ ≤ 2
  in_d : ∀ x, ‖inner.d x‖ ≤ η
  out_d : ∀ x, ‖outer.d x‖ ≤ η
  in_zero : ∀ x, 5*R ≤ |x| → inner.f x = 0
  in_one : ∀ x, |x| ≤ 2*R → inner.f x = 1
  out_zero : ∀ x, 7*R ≤ |x| → outer.f x = 0
  out_one : ∀ x, |x| ≤ 5*R → outer.f x = 1
  partition : ∀ x, |x| ≤ 5*R →
    inner.f x + inner.f (x+8*R) + inner.f (x+ -(8*R)) = 1

theorem exists_fold {η : ℝ} (hη : 0 < η) (r : ℝ) :
    ∃ R ≥ r, Nonempty (Fold η R) := by
  obtain ⟨p,T,h0,h1,hb,hd⟩ := ramp 0 (half_pos hη)
  let R := max (max 1 r) T
  have hR : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have ht : T ≤ R := le_max_right _ _
  have hi (b x : ℝ) : ‖(strip p b).f x‖ ≤ 2 := by
    exact (norm_sub_le (p.f (x+b)) (p.f (x-b))).trans (by linarith [hb (x+b),hb (x-b)])
  have hj (b x : ℝ) : ‖(strip p b).d x‖ ≤ η := by
    exact (norm_sub_le (p.d (x+b)) (p.d (x-b))).trans (by linarith [hd (x+b),hd (x-b)])
  have hz (b x : ℝ) (hh : 0 ≤ b) (hx : b+R ≤ |x|) : (strip p b).f x = 0 := by
    change p.f (x+b) - p.f (x-b) = 0
    rcases le_total x 0 with he|he
    · rw [abs_of_nonpos he] at hx
      rw [h0 _ (by linarith),h0 _ (by linarith),sub_zero]
    rw [abs_of_nonneg he] at hx
    rw [h1 _ (by linarith),h1 _ (by linarith),sub_self]
  have ho (b x : ℝ) (hx : |x| ≤ b-R) : (strip p b).f x = 1 := by
    rw [abs_le] at hx
    change p.f (x+b) - p.f (x-b) = 1
    rw [h1 _ (by linarith),h0 _ (by linarith),sub_zero]
  have hz' (x : ℝ) (hx : 5*R ≤ |x|) : (strip p (4*R)).f x = 0 :=
    hz _ x (by positivity) (by linarith)
  refine ⟨R,(le_max_right _ _).trans (le_max_left _ _),⟨strip p (4*R),strip p (6*R),
    hR,?_,hi _,hi _,hj _,hj _,hz',fun x hx => ho _ _ (by linarith),
    fun x hx => hz _ _ (by positivity) (by linarith),fun x hx => ho _ _ (by linarith),?_⟩⟩
  · apply HasCompactSupport.intro (isCompact_Icc (a := -(5*R)) (b := 5*R))
    intro x hx
    exact hz' x (le_of_not_ge (fun h => hx (abs_le.mp h)))
  intro x hx
  rw [abs_le] at hx
  change p.f (x+4*R) - p.f (x-4*R) + (p.f (x+8*R+4*R) - p.f (x+8*R-4*R)) +
    (p.f (x+ -(8*R)+4*R) - p.f (x+ -(8*R)-4*R)) = 1
  rw [h1 (x+8*R+4*R) (by linarith),h0 (x+ -(8*R)-4*R) (by linarith),
    show x+8*R-4*R = x+4*R by ring,show x+ -(8*R)+4*R = x-4*R by ring]
  ring

namespace Fold
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {η R : ℝ} (q : Fold η R) (a : Y →L[ℝ] Z)

def repeatGraph : Domain a →L[ℝ] Domain a :=
  cut a q.outer + (move a (8*R)).comp (cut a q.outer) +
    (move a (-(8*R))).comp (cut a q.outer)

def output := (cut a q.inner).comp (q.repeatGraph a)

def repeatSource (g : C₀(ℝ,Z)) (t : ℝ) : Z :=
  q.outer.f t • g t + q.outer.f (t+8*R) • g (t+8*R) +
    q.outer.f (t+ -(8*R)) • g (t+ -(8*R))

lemma repeat_val (h : Domain a) (t : ℝ) :
    val a (q.repeatGraph a h) t = q.repeatSource (val a h) t := rfl

lemma triple_norm {x y z : Y} {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ b) :
    ‖x+y+z‖ ≤ 3*b :=
  (norm_add_le _ _).trans (by linarith [norm_add_le x y])

lemma repeat_bound (g : C₀(ℝ,Z)) (t : ℝ) : ‖q.repeatSource g t‖ ≤ 6*‖g‖ := by
  have hi (x : ℝ) : ‖q.outer.f x • g x‖ ≤ 2*‖g‖ :=
    (norm_smul_le _ _).trans (mul_le_mul (q.out_le _) (point_le g _) (norm_nonneg _) (by norm_num))
  exact (triple_norm (hi t) (hi _) (hi _)).trans_eq (by ring)

lemma repeat_cancel (g : C₀(ℝ,Y)) (t : ℝ) (ht : |t| ≤ 5*R) :
    q.inner.f t • q.repeatSource g t +
    q.inner.f (t+8*R) • q.repeatSource g (t+8*R) +
    q.inner.f (t+ -(8*R)) • q.repeatSource g (t+ -(8*R)) = q.repeatSource g t := by
  have hr := q.pos
  have h₀ := abs_le.mp ht
  have h₁ : q.inner.f (t+8*R) • q.repeatSource g (t+8*R) =
      q.inner.f (t+8*R) • q.repeatSource g t := by
    rcases le_or_gt (5*R) |t+8*R| with hv|hv
    · rw [q.in_zero _ hv,zero_smul,zero_smul]
    have hh := abs_lt.mp hv
    have h₂ := q.out_zero (t+8*R+8*R) (by linarith [le_abs_self (t+8*R+8*R)])
    have h₃ := q.out_zero (t+ -(8*R)) (by linarith [neg_le_abs (t+ -(8*R))])
    unfold repeatSource
    rw [h₂,h₃,add_neg_cancel_right,zero_smul,zero_smul,add_zero,add_zero]
    exact congrArg (_ • ·) (add_comm _ _)
  have h₂ : q.inner.f (t+ -(8*R)) • q.repeatSource g (t+ -(8*R)) =
      q.inner.f (t+ -(8*R)) • q.repeatSource g t := by
    rcases le_or_gt (5*R) |t+ -(8*R)| with hv|hv
    · rw [q.in_zero _ hv,zero_smul,zero_smul]
    have hh := abs_lt.mp hv
    have h₃ := q.out_zero (t+ -(8*R)+ -(8*R)) (by linarith [neg_le_abs (t+ -(8*R)+ -(8*R))])
    have h₄ := q.out_zero (t+8*R) (by linarith [le_abs_self (t+8*R)])
    unfold repeatSource
    rw [h₃,h₄,neg_add_cancel_right,zero_smul,zero_smul,add_zero,add_zero]
    exact congrArg (_ • ·) (add_comm _ _)
  rw [h₁,h₂,← add_smul,← add_smul,q.partition t ht,one_smul]

end Fold
end Shock.Fredholm
