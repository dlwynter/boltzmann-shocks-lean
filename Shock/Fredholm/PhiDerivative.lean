import Shock.Fredholm.FullIndex
import Shock.Fredholm.BoundedMap
import Shock.Fredholm.StrictShock
import Shock.Fredholm.Continuation.Reduction

/-! Identification of the partial derivative of the residual and the
total Fredholm index along actual nonnegative profiles. -/
noncomputable section
open Filter Topology MeasureTheory
open HardSpheres (V W W_pos integrable_inv_W)
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma quadratic_residual_derivative (T C : Endomorphism X) (p : Functional X)
    (B : X →L[ℝ] Endomorphism X) (hs : ∀ x y, B x y = B y x) (e x : X) :
    HasFDerivAt (fun u => (u + T (C u + e - halfSquare B u),p u))
      ((residual T (C - B x)).prod p) x := by
  have hd := quadratic_derivative B (halfSquare B) hs (by
    intro u
    unfold halfSquare
    module) x
  have he := (C.hasFDerivAt.add_const e).sub hd
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).add (T.hasFDerivAt.comp x he)).prodMk p.hasFDerivAt

lemma partial_derivative {P : ℝ × X → Y} {z : ℝ × X} (hc : ContDiffAt ℝ 2 P z)
    {D : X →L[ℝ] Y} (hd : HasFDerivAt (fun x => P (z.1,x)) D z.2) :
    (fderiv ℝ P z).comp (ContinuousLinearMap.inr ℝ ℝ X) = D := by
  have h : HasFDerivAt (fun x => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ X) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp z.2 h).unique hd

lemma index_one_total [CompleteSpace X] [CompleteSpace Y]
    {P : ℝ × X → Y} {z : ℝ × X} (hc : ContDiffAt ℝ 2 P z)
    {D : X →L[ℝ] Y} (hd : (fderiv ℝ P z).comp (ContinuousLinearMap.inr ℝ ℝ X) = D)
    (hf : D.IsFredholm) (hi : D.index = 0) : Continuation.IndexOne P z := by
  subst D
  have h := Continuation.isFredholm_inr_real (E := X)
  have ht := h.comp_iff_left.mp hf
  rw [ht.index_comp h,Continuation.index_inr_real] at hi
  exact ⟨hc,ht,by omega⟩

end

abbrev partialPhi (b : Lifting) (z : State) :=
  (boundedOperator (shockField b (reconstruct z))).prod phase

theorem Phi_fiber (b : Lifting) (z : State) :
    HasFDerivAt (fun x => Phi b (z.1,x)) (partialPhi b z) z.2 := by
  unfold partialPhi boundedOperator
  rw [correction_shift]
  exact quadratic_residual_derivative (X := KineticPath) freePath (baseCorrection b z.1)
    phase pathB pathB_symm (baseError z.1) z.2

theorem Phi_partial (b : Lifting) {z : State} (hm : 1 < z.1) :
    (fderiv ℝ (Phi b) z).comp (ContinuousLinearMap.inr ℝ ℝ KineticPath) = partialPhi b z :=
  partial_derivative (X := KineticPath) (Y := Target) (Phi_smooth b hm) (Phi_fiber b z)

lemma StrictlyPositive.density_pos {f : Velocity} (hf : StrictlyPositive f) : 0 < density f := by
  have hi : Integrable (physical f) := by
    apply (integrable_inv_W.const_mul ‖f‖).mono' (physical_cont f).aestronglyMeasurable
    exact Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs,le_mul_inv_iff₀ (W_pos v),mul_comm]
      exact physical_bound f _
  rw [density_apply]
  exact integral_pos_of_integrable_nonneg_nonzero (physical_cont f) hi
    (fun v => (hf v).le) (hf 0).ne'

theorem shock.admissible {m : ℝ} (hm : 1 < m) {F : BVelocity} (h : shock m F) :
    Admissible F (upstream m).M (downstream m hm.le).M := by
  rw [← rightGas_eq]
  exact ⟨h.1.1,h.1.2.1,fun x => ⟨h.2 x,(h.positive x).density_pos⟩⟩

def physicalZero (z : State) : Prop := shock z.1 (reconstruct z)

theorem Phi_index (b : Lifting) (hb : ∀ p, moments (b p) = p)
    {z : State} (hm : 1 < z.1) (h : physicalZero z) : Continuation.IndexOne (Phi b) z := by
  obtain ⟨_,_,_,_,_,_,hf,hi⟩ := physical_index b hb z.1 hm _ (shock.admissible hm h)
  exact index_one_total (X := KineticPath) (Y := Target) (Phi_smooth b hm) (Phi_partial b hm) hf hi

end Shock.Fredholm
