import Shock.PathLimits
import Mathlib.Analysis.Normed.Ring.Units

/-! The local topology on bounded sequences of paths. In source
coordinates we use the same stored functions as in Y. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

abbrev Op := Path →L[ℝ] Path

def LocalOperator (A : Op) := ∀ (u : ℕ → Path) (f : Path) (B : ℝ),
  (∀ n, ‖u n‖ ≤ B) → LocalLimit u f → LocalLimit (fun n => A (u n)) (A f)

/-- One subsequence works simultaneously on all compact intervals. -/
def LocallyCompactOp (A : Op) := ∀ (u : ℕ → Path) (B : ℝ),
  (∀ n, ‖u n‖ ≤ B) → ∃ (i : ℕ → ℕ) (f : Path), StrictMono i ∧ LocalLimit (fun n => A (u (i n))) f

variable {A H U : Op}

theorem op_bound (A : Op) {u : ℕ → Path} {B : ℝ} (h : ∀ n, ‖u n‖ ≤ B) (n : ℕ) :
    ‖A (u n)‖ ≤ ‖A‖*B :=
  (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h n) (norm_nonneg _))

theorem LocalOperator.mul (h : LocalOperator H) (u : LocalOperator U) : LocalOperator (H*U) :=
  fun f g B hb hl => h _ _ _ (op_bound U hb) (u f g B hb hl)

theorem local_id : LocalOperator 1 := fun _ _ _ _ h => h

theorem LocalOperator.add (h : LocalOperator H) (u : LocalOperator U) : LocalOperator (H+U) :=
  fun f g B hb hl => (h f g B hb hl).add (u f g B hb hl)

theorem LocalOperator.sub (h : LocalOperator H) (u : LocalOperator U) : LocalOperator (H-U) :=
  fun f g B hb hl => (h f g B hb hl).sub (u f g B hb hl)

theorem LocallyCompactOp.left (h : LocallyCompactOp H) (u : LocalOperator U) :
    LocallyCompactOp (U*H) := by
  intro f B hb
  obtain ⟨i,g,hi,hg⟩ := h f B hb
  exact ⟨i,U g,hi,u _ g (‖H‖*B) (fun n => op_bound H hb (i n)) hg⟩

theorem LocallyCompactOp.add (h : LocallyCompactOp H) (u : LocallyCompactOp U) :
    LocallyCompactOp (H+U) := by
  intro f B hb
  obtain ⟨i,g,hi,hg⟩ := h f B hb
  obtain ⟨j,k,hj,hk⟩ := u (f ∘ i) B (fun n => hb (i n))
  exact ⟨i ∘ j,g+k,hi.comp hj,(hg.subseq hj.tendsto_atTop).add hk⟩

theorem LocalOperator.limit {L : ℕ → Op} (ht : Tendsto L atTop (𝓝 A))
    (h : ∀ n, LocalOperator (L n)) : LocalOperator A := by
  intro f g B hb hl
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have hs : Tendsto (fun j => ‖A-L j‖ * (‖g‖+B)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A) |>.sub ht).norm.mul_const (‖g‖+B))
  obtain ⟨j,hj⟩ := (hs.eventually (gt_mem_nhds (half_pos he))).exists
  have hk := (tendstoLocallyUniformly_iff_forall_isCompact.mp (h j f g B hb hl)) K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hk _ (half_pos he)] with n hn x hx
  have e (p : Path) : dist (A p x) (L j p x) ≤ ‖A-L j‖ * ‖p‖ := by
    refine (BoundedContinuousFunction.dist_coe_le_dist _).trans ?_
    rw [dist_eq_norm]
    exact (A-L j).le_opNorm p
  have hu := (e (f n)).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  rw [dist_comm] at hu
  exact (dist_triangle _ (L j g x) _).trans_lt ((add_le_add (e g)
    ((dist_triangle _ (L j (f n) x) _).trans (add_le_add (hn x hx).le hu))).trans_lt (by linarith))

def resolvent (H : Op) (h : ‖H‖ < 1) : Op := ↑(Units.oneSub H h)⁻¹

theorem resolvent_left (h : ‖H‖ < 1) : (1-H) * resolvent H h = 1 :=
  Units.mul_inv (Units.oneSub H h)
theorem resolvent_right (h : ‖H‖ < 1) : resolvent H h * (1-H) = 1 :=
  Units.inv_mul (Units.oneSub H h)

theorem LocalOperator.resolvent (hl : LocalOperator H) (h : ‖H‖ < 1) :
    LocalOperator (Shock.resolvent H h) := by
  let R := Shock.resolvent H h
  have he : R-H*R = 1 := by simpa only [sub_mul,one_mul] using resolvent_left h
  have ht : Tendsto (fun n : ℕ => R-H^n*R) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds (x := R)).sub
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const R)
  refine LocalOperator.limit ht (fun n => ?_)
  induction n with
  | zero =>
    simpa using local_id.sub local_id
  | succ n ih =>
    have hx : R-H^(n+1)*R = 1 + H*(R-H^n*R) := by
      rw [pow_succ',mul_assoc,mul_sub,← he]
      abel
    rw [hx]
    exact local_id.add (hl.mul ih)

theorem reduced_square (h : ‖H‖ < 1) (hh : LocalOperator H) (hu : LocalOperator U)
    (h₁ : LocallyCompactOp (U*U)) (h₂ : LocallyCompactOp (H*U)) :
    (1-H)*(1-resolvent H h * U) = 1-(H+U) ∧ LocallyCompactOp ((resolvent H h * U)^2) := by
  let R := resolvent H h
  have hr := hh.resolvent h
  constructor
  · rw [mul_sub,mul_one,← mul_assoc,resolvent_left,one_mul,sub_add_eq_sub_sub]
  have he : R = 1+R*H := by
    have he : R - R*H = 1 := by simpa only [mul_sub,mul_one] using resolvent_right h
    exact sub_eq_iff_eq_add.mp he
  have hx : (R*U)^2 = R*(U*U + U*(R*(H*U))) := by
    calc
      _ = R*(U*(R*U)) := by rw [sq,mul_assoc]
      _ = R*(U*((1+R*H)*U)) := by conv => lhs; rhs; rhs; lhs; rw [he]
      _ = _ := by rw [add_mul,one_mul,mul_assoc,mul_add]
  change LocallyCompactOp ((R*U)^2)
  rw [hx]
  exact (h₁.add ((h₂.left hr).left hu)).left hr
end Shock
