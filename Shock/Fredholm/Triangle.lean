import Shock.Fredholm.Split

/-! The triangular operator retains all coupling into the scalar equation.
Only the transverse output and the scalar coefficient on rStar have to be
perturbed in the second solve. -/
noncomputable section
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def scalarWeight (k : ℝ) : BPath ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (slowDrift k) (slowDrift_cont k) |k|
    (fun x => by
      change |k*(1-2*step k x)| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by
        constructor <;> linarith [(step_lt k x), (step_pos k x)])))

abbrev slowMult (k : ℝ) := scale (Y := ℝ) (scalarWeight k)
abbrev GraphMap := KineticDomain →L[ℝ] KineticPath
abbrev pathFast (b : Lifting) : PathOp := position.comp (fast b)

variable (b : Lifting) (k : ℝ) (R : PathOp)

def discrepancy : Endomorphism ScalarPath := (ac b).comp (R.comp tangentPath) - slowMult k
def coupling : ScalarForm := (ac b).comp R - (discrepancy b k R).comp (amp b)
def triangle : GraphMap := sonicLine b - sourcePath.comp ((coupling b k R).comp position)
def leftover : PathOp := R - sourcePath.comp (coupling b k R)

lemma discrepancy_apply (y : ScalarPath) :
    discrepancy b k R y = ac b (R (tangentPath y)) - slowMult k y := rfl

lemma coupling_apply (v : KineticPath) :
    coupling b k R v = ac b (R v) - discrepancy b k R (amp b v) := rfl

lemma triangle_apply (h : KineticDomain) :
    triangle b k R h = sonicLine b h - sourcePath (coupling b k R (position h)) := rfl

lemma leftover_apply (v : KineticPath) :
    leftover b k R v = R v - sourcePath (ac b (R v)) +
      sourcePath (discrepancy b k R (amp b v)) := by
  change R v - sourcePath (coupling b k R v) = _
  rw [coupling_apply,map_sub,sub_sub_eq_add_sub,add_sub_right_comm]

lemma ac_leftover (v : KineticPath) :
    ac b (leftover b k R v) = discrepancy b k R (amp b v) := by
  rw [leftover_apply,map_add,map_sub,ac_unit,ac_unit,sub_self,zero_add]

lemma triangle_sub (h : KineticDomain) :
    triangle b k R h - leftover b k R (position h) = sonicLine b h - R (position h) :=
  sub_sub_sub_cancel_right _ _ _

lemma coupling_sum {w : KineticPath} (hw : amp b w = 0) (y : ScalarPath) :
    coupling b k R (w + tangentPath y) = ac b (R w) + slowMult k y := by
  rw [coupling_apply,map_add (amp b),hw,zero_add,amp_unit,discrepancy_apply,map_add R,
    map_add (ac b)]
  abel

lemma fast_triangle (h : KineticDomain) :
    fast b (triangle b k R h) = fast b (sonicLine b h) := by
  rw [triangle_apply,map_sub,fast_zero,sub_zero]

lemma triangle_ode (hb : ∀ q, moments (b q) = q) (h : KineticDomain) :
    ScalarODE k (ac b (triangle b k R h) + ac b (R (pathFast b (triangle b k R h))) : ScalarPath)
      (amp b (position h)) := by
  have he : ac b (sonicLine b h) = slowMult k (amp b (position h)) +
      (ac b (triangle b k R h) + ac b (R (pathFast b (triangle b k R h)))) := by
    change _ = _ + (_ + ac b (R (position (fast b _))))
    rw [fast_triangle,triangle_apply,map_sub (ac b),ac_unit]
    have hh := (congrArg (coupling b k R) (split_path b hb h)).trans
      (coupling_sum b k R (fast_data b hb _).1 _)
    rw [hh]
    abel
  intro x
  have hd := amp_deriv b hb h x
  rw [he] at hd
  exact hd

theorem triangle_onto (hb : ∀ q, moments (b q) = q) (hk : 0 < k)
    (f : KineticPath) (c : ℝ) :
    ∃ h : KineticDomain, triangle b k R h = f ∧ phaseOnGraph h = c := by
  let w := fast b f
  obtain ⟨hw,he⟩ := fast_data b hb f
  let q := ac b f + ac b (R (position w))
  obtain ⟨y,⟨hy,hc⟩,_⟩ := scalar_inverse hk q (c - phaseOnGraph w)
  let z := slowMult k y + q
  obtain ⟨u,hu,hu'⟩ := pure_mode b y z hy
  refine ⟨w+u,?_,?_⟩
  · have hz : z = ac b f + coupling b k R (position w + tangentPath y) := by
      rw [coupling_sum b k R hw]
      unfold z q
      abel
    rw [triangle_apply,map_add position,hu,map_add (sonicLine b),hu',hz,map_add sourcePath]
    unfold w
    rw [he]
    abel
  · rw [map_add phaseOnGraph,show phaseOnGraph u = y 0 from
      (congrArg phase hu).trans (phase_tangent y),hc,add_sub_cancel]

end Shock.Fredholm
