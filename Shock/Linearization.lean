import Shock.ProfileMoments
import Shock.Reduction
import Shock.LowerWeight
import Shock.Columns

/-! The derivative of the corrected collision term and the specialization
of the reduction to the flux columns used for signed solutions. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


def project (i : Fin 5) : Functional :=
  (testCLM (fun v => bracket v * psi i v)
    (continuous_bracket.measurable.mul (psi_invariant i).meas) (C := 1) (by
      intro v
      have ha := psi_le i v
      have ht : bracket v ≤ E v := by nlinarith [bracket_sq v,one_le_bracket v]
      rw [abs_mul,abs_of_pos (bracket_pos _),one_mul,sq]
      exact mul_le_mul ht ha (abs_nonneg _) (E_pos _).le)).comp normalize.toLinearIsometry.toContinuousLinearMap

theorem project_eq (i) (g : Shock.Z) : project i g = ∫ v, psi i v * source g v := by
  change (∫ v, bracket v * psi i v * phys (normalize g) v) = _
  apply integral_congr_ae
  filter_upwards [] with v
  rw [normalize_eq]; have := bracket_pos v; field_simp

theorem project_advect (i) (g : Y) : project i (advect g) = flux (psi i) g := by
  rw [project_eq,flux]
  simp_rw [advect_source,mul_left_comm (psi i _),mul_assoc]

def Columns.correction (B : Columns) : Correction :=
  finiteCorrection (fun i _ => lowerWeight (B.col i)) (fun i _ => -project i)

theorem constant_ends {X : Type} [MetricSpace X] (x : X) : WithEnds (fun _ => x) :=
  ⟨continuous_const,x,x,tendsto_const_nhds,tendsto_const_nhds⟩

theorem Columns.collective (B : Columns) : Collective B.correction :=
  collective_finite (fun _ => constant_ends _) (fun _ => constant_ends _)

theorem source_sum (g : Fin 5 → Shock.Z) (v) :
    source (∑ i, g i) v = ∑ i, source (g i) v := by
  simp only [Fin.sum_univ_five,source,weighted_add,add_mul,add_div]

theorem Columns.correction_eq (B : Columns) (g : Y) (x v) :
    source (B.correction x (advect g)) v =
      -∑ i, flux (psi i) g * phys (B.col i) v := by
  rw [Columns.correction,finiteCorrection_apply,source_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_apply,project_advect,← lowerWeight_eq]
  simp only [source,weighted_smul]; ring

def forceMap (B : Columns) (m : ℝ) (g : Y) : Shock.Z :=
  collisionForm g g + B.correction 0 (advect (g-left m))

theorem forceMap_eq (B m g v) : source (forceMap B m g) v = force B m g v := by
  have he (i) : flux (psi i) (g-left m) = defect m i g := by
    rw [defect,← project_advect,← project_advect,← project_advect,map_sub,map_sub]
  have hs (p q : Shock.Z) : source (p+q) v = source p v + source q v := by
    rw [source,weighted_add,add_mul,add_div]; rfl
  rw [forceMap,hs,collisionForm_eq,B.correction_eq]
  simp_rw [he,force,sub_eq_add_neg]

def forceDerivative (B : Columns) (g : Y) : Y →L[ℝ] Shock.Z :=
  linearSource g - binaryLoss.flip g + (B.correction 0).comp advect

theorem hasFDerivAt_forceMap (B : Columns) (m : ℝ) (g : Y) :
    HasFDerivAt (forceMap B m) (forceDerivative B g) g := by
  have ha := (collisionForm.hasFDerivAt (x := g)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) (x := g))
  have hb := ((B.correction 0).comp advect).hasFDerivAt.comp g
    ((hasFDerivAt_id (𝕜 := ℝ) (x := g)).sub_const (left m))
  convert ha.add hb using 1
  · rfl
  ext h
  change linearSource g h - binaryLoss h g + B.correction 0 (advect h) =
    collisionForm g h + collisionForm h g + B.correction 0 (advect h)
  rw [linearSource_derivative]

theorem forceDerivative_eq (B : Columns) (A : Path) (x : ℝ) (g : Y) :
    forceDerivative B (A x) g =
      sliceSource A B.correction x g - binaryLoss g (A x) := by
  change linearSource (A x) g - binaryLoss g (A x) + B.correction 0 (advect g) =
    linearSource (A x) g + B.correction x (advect g) - binaryLoss g (A x)
  have he : B.correction 0 (advect g) = B.correction x (advect g) := by
    rw [Columns.correction,finiteCorrection_apply,finiteCorrection_apply]
  rw [he]; abel

theorem Profile.reduction {m : ℝ} {A : Path} (ha : Profile m A) (hm : 1 ≤ m) (B : Columns) :
    ReducedCompactness A B.correction := by
  obtain ⟨c,_,hc,_,h⟩ := frequency_bounds m
  have hk : WithEnds A := ⟨A.continuous,_,_,ha.upstream,ha.downstream⟩
  exact reduced_compactness ha.nonneg hk.compact hc
    (fun x v => (h m ⟨hm,le_rfl⟩ A ha x v).1) B.collective
end Shock

