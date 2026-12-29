import Shock.HighOutput

/-! The intermediate flight has compact support in velocity.
Only the normal-velocity multiple is required to be Lipschitz in space. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


structure Intermediate (F : ℕ → Path) (B D S : ℝ) : Prop where
  bound : ∀ n, ‖F n‖ ≤ B
  support : ∀ n x v, S ≤ E v → evalW (F n) x v = 0
  inc : ∀ n x y, ‖advect (F n x - F n y)‖ ≤ D*|x-y|

theorem intermediate_exists {A : Path} {c L r : ℝ} {T X : Op} (N : Op)
    (hd : Damping (rateCoeff A) c L) (ht : Solves (rateCoeff A) T)
    (hr : 0 < r) (hx : Multiplies (fun _ => radialCut r) X)
    {f : ℕ → Path} {P : ℝ} (hf : ∀ n, ‖f n‖ ≤ P) :
    ∃ B D S, Intermediate (fun n => (T*X*N) (f n)) B D S := by
  refine ⟨_,(1+L*‖T‖)*(‖X*N‖*P),1+(2*r)^2,op_bound _ hf,?_,?_⟩
  · intro n x v hv
    apply abs_nonpos_iff.mp
    refine ht.compare hd le_rfl (F := X (N (f n))) (fun y => ?_) x
    rw [hx]; dsimp only; rw [radialCut_outer hr hv,zero_mul,abs_zero,mul_zero]
  intro n x y
  have := hd.pos.trans_le hd.le
  have := (norm_nonneg _).trans (hf 0)
  refine norm_of_coord (g := normalize (advect (_ - _))) (by positivity) (fun v => ?_)
  exact (ht.increment hd ((X*N) (f n)) v x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (op_bound (X*N) hf n) (by positivity)) (abs_nonneg _))

variable {A : Path} {R : Correction} {N : Op} {F : ℕ → Path} {B D S : ℝ}

theorem Intermediate.nn (h : Intermediate F B D S) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0)

theorem Intermediate.norm (h : Intermediate F B D S) (n x) : ‖F n x‖ ≤ B :=
  ((F n).norm_coe_le_norm _).trans (h.bound _)

theorem Intermediate.tight (h : Intermediate F B D S)
    (ha : IsCompact (closure (range A))) (hr : Collective R) (hn : Represents A R N) :
    Tight (fun n => N (F n)) := by
  intro ε he
  let M := ‖A‖+B
  have hm := h.nn
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt he (opCost*M+2*velocityMass*B+1)
  obtain ⟨a,h₁,ht⟩ := uniform_tails ha hδ
  obtain ⟨K,hK,hk⟩ := hr.images B
  obtain ⟨b,_,hu⟩ := uniform_tails hK hδ
  refine ⟨max b (2*max S a),fun n x v hv => ?_⟩
  obtain ⟨hb,hv⟩ := max_le_iff.mp hv
  have hco := hu _ (hk x _ ((advect_bound _).trans (h.norm n x))) v hb
  have hp := ht _ (subset_closure (mem_range_self x))
  have hg := pair_small (M := M) (R := max S a)
    ((A.norm_coe_le_norm x).trans (le_add_of_nonneg_right hm))
    ((h.norm n x).trans (le_add_of_nonneg_left (norm_nonneg A))) hδ.le
    (fun p h' => hp p ((le_max_right _ _).trans h'))
    (fun q h' => by change |evalW (F n) x q| ≤ _
                    rw [h.support n x q ((le_max_left _ _).trans h'),abs_zero]; exact hδ.le) hv
  have hv' : a ≤ E v := by linarith [le_max_right S a]
  have ht' : |lossCoord (A x) (F n x) v| ≤ δ * (2*velocityMass)*B :=
    (lossCoord_le _ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (hp v hv') (by have := velocityMass_nonneg; positivity))
      (h.norm _ _) (norm_nonneg _) (by have := velocityMass_nonneg; positivity))
  change |evalW (N (F n)) x v| ≤ ε
  rw [hn.coord]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hg ht')) hco).trans ?_)
  linarith only [hd]

end Shock

