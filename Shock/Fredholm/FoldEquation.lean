import Shock.Fredholm.Fold

/-! Compact auxiliary problem and exact cancellation on the middle interval. -/
noncomputable section
open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Fold

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {η R : ℝ} (q : Fold η R) (a B D : Y →L[ℝ] Z)

def aux := line a (frozen D) +
  (defect a (frozen B) (frozen D) q.inner).comp (q.repeatGraph a)

lemma aux_apply (h : Domain a) (t : ℝ) :
    q.aux a B D h t = line a (frozen D) h t + (B-D) (val a (q.output a h) t) := by
  change _ + defect a (frozen B) (frozen D) q.inner (q.repeatGraph a h) t = _
  rw [defect_apply,output,ContinuousLinearMap.comp_apply,cut_val,map_smul]
  rfl

def comm (h : Domain a) (t : ℝ) := q.outer.d t • a (val a h t)
def total (h : Domain a) (t : ℝ) :=
  q.comm a h t + q.comm a h (t+8*R) + q.comm a h (t+ -(8*R))

lemma outer_eq (h : Domain a) (t : ℝ) :
    line a (frozen D) (cut a q.outer h) t =
      q.outer.f t • q.aux a B D h t - (B-D) (q.inner.f t • val a (q.repeatGraph a h) t)
      + q.comm a h t := by
  rw [aux_apply,line_apply,line_apply,output,ContinuousLinearMap.comp_apply,cut_val,cut_grad,cut_val,
    map_smul,smul_add,smul_add]
  have he : q.outer.f t • (B-D) (q.inner.f t • val a (q.repeatGraph a h) t) =
      (B-D) (q.inner.f t • val a (q.repeatGraph a h) t) := by
    rcases le_total |t| (5*R) with ht|ht
    · rw [q.out_one _ ht,one_smul]
    rw [q.in_zero _ ht,zero_smul,map_zero,smul_zero]
  rw [he]
  unfold comm
  abel

lemma repeat_eq (h : Domain a) (t : ℝ) (ht : |t| ≤ 5*R) :
    line a (frozen B) (q.repeatGraph a h) t =
      q.repeatSource (q.aux a B D h) t + q.total a h t := by
  have h₁ : line a (frozen B) (q.repeatGraph a h) t =
      line a (frozen D) (q.repeatGraph a h) t + (B-D) (val a (q.repeatGraph a h) t) := by
    rw [line_apply,line_apply,sub_apply]
    change _ + B _ = _ + D _ + _
    abel
  rw [h₁,repeatGraph,add_apply,add_apply,map_add,map_add,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ZeroAtInftyContinuousMap.add_apply,
    ZeroAtInftyContinuousMap.add_apply,move_line,move_line,outer_eq,outer_eq,outer_eq]
  have hh := q.repeat_cancel (val a h) t ht
  simp only [← repeat_val q a h] at hh
  have hk := congrArg (B-D) hh
  rw [map_add,map_add] at hk
  change _ + (B-D) (val a (q.repeatGraph a h) t) = _
  rw [← hk]
  unfold total
  change _ = q.outer.f t • q.aux a B D h t + q.outer.f (t+8*R) • q.aux a B D h (t+8*R) +
    q.outer.f (t+ -(8*R)) • q.aux a B D h (t+ -(8*R)) + _
  abel

def error (h : Domain a) (t : ℝ) :=
  q.inner.f t • q.total a h t + q.inner.d t • a (val a (q.repeatGraph a h) t)

lemma output_eq (h : Domain a) (t : ℝ) :
    line a (frozen B) (q.output a h) t =
      q.inner.f t • q.repeatSource (q.aux a B D h) t + q.error a h t := by
  have he : line a (frozen B) (q.output a h) t =
      q.inner.f t • line a (frozen B) (q.repeatGraph a h) t +
        q.inner.d t • a (val a (q.repeatGraph a h) t) := by
    rw [line_apply,line_apply,output,ContinuousLinearMap.comp_apply,cut_val,cut_grad,
      map_smul,smul_add]
    abel
  rw [he,error]
  rcases le_total |t| (5*R) with ht|ht
  · rw [q.repeat_eq a B D h t ht,smul_add,add_assoc]
  rw [q.in_zero _ ht,zero_smul,zero_smul,zero_smul,zero_add,zero_add]

lemma error_bound (hη : 0 < η) (h : Domain a) (t : ℝ) :
    ‖q.error a h t‖ ≤ 12*‖a‖*η*‖h‖ := by
  have hh (x : ℝ) : ‖q.comm a h x‖ ≤ η * (‖a‖ * ‖h‖) := by
    rw [comm,norm_smul]
    exact mul_le_mul (q.out_d _) ((a.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((point_le _ _).trans (val_le _ h)) (norm_nonneg _)))
      (norm_nonneg _) hη.le
  have hi : ‖val a (q.repeatGraph a h) t‖ ≤ 6*‖h‖ := by
    rw [repeat_val]
    exact (q.repeat_bound _ _).trans (mul_le_mul_of_nonneg_left (val_le _ _) (by norm_num))
  rw [error]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have ht : ‖q.total a h t‖ ≤ 3*(η*(‖a‖*‖h‖)) := triple_norm (hh _) (hh _) (hh _)
  refine (add_le_add (mul_le_mul (q.in_le _) ht (norm_nonneg _) (by norm_num))
    (mul_le_mul (q.in_d _) ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
      (norm_nonneg _) hη.le)).trans_eq ?_
  ring

lemma output_bound (hη : 0 < η) (h : Domain a) :
    ‖line a (frozen B) (q.output a h)‖ ≤ 12*‖q.aux a B D h‖ + 12*‖a‖*η*‖h‖ := by
  refine sup_le (by positivity) fun t => ?_
  rw [q.output_eq a B D]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (q.error_bound a hη h t)
  rw [norm_smul]
  exact (mul_le_mul (q.in_le _) (q.repeat_bound _ _) (norm_nonneg _) (by norm_num)).trans_eq
    (by ring)

end Shock.Fredholm.Fold
