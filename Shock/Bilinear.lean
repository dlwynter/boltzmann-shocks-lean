import Shock.BilinearBound
/-! The quadratic map and derivative in velocity Banach spaces. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

abbrev SourceMap := Y →L[ℝ] Y →L[ℝ] Shock.Z

/-- Multiplication of physical sources by 1/⟨v⟩ is the identity in stored coordinates. -/
def normalize : Shock.Z ≃ₗᵢ[ℝ] Y := LinearIsometryEquiv.refl ℝ _
theorem normalize_eq (s : Shock.Z) (v) : phys (normalize s) v = source s v / bracket v := by
  change s.val v / W v = _
  rw [source]; have := bracket_pos v; have := W_pos v; field_simp

theorem weighted_ext {f g : Weighted} (h : ∀ v, f.val v = g.val v) :
    f = g := (ZeroAtInftyContinuousMap.ext h)
theorem weighted_add (g h : Weighted) (v) : (g+h).val v = g.val v + h.val v := rfl
theorem weighted_smul (s : ℝ) (g : Weighted) (v) : (s • g).val v = s * g.val v := rfl

def make_pair (A : Y → Y → V → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (cont : ∀ g h, Continuous (A g h))
    (tail : ∀ g h, Tendsto (A g h) (cocompact V) (𝓝 0))
    (bound : ∀ g h v, |A g h v| ≤ C * ‖g‖ * ‖h‖)
    (left : ∀ (s t : ℝ) (g h k : Y) v, A (s • g + t • h) k v = s*A g k v + t*A h k v)
    (right : ∀ (s t : ℝ) (g h k : Y) v, A k (s • g + t • h) v = s*A k g v + t*A k h v) :
    SourceMap := by
  let P (g h) : Shock.Z := ⟨⟨A g h,cont g h⟩,tail g h⟩
  let L : Y →ₗ[ℝ] Y →ₗ[ℝ] Shock.Z := LinearMap.mk₂ ℝ P
    (fun g h k => weighted_ext fun v => by
      change A (g+h) k v = A g k v + A h k v
      simpa using left 1 1 g h k v)
    (fun s g k => weighted_ext fun v => by
      change A (s • g) k v = s*A g k v
      simpa using left s 0 g g k v)
    (fun k g h => weighted_ext fun v => by
      change A k (g+h) v = A k g v + A k h v
      simpa using right 1 1 g h k v)
    (fun s k g => weighted_ext fun v => by
      change A k (s • g) v = s*A k g v
      simpa using right s 0 g g k v)
  exact L.mkContinuous₂ C (fun g h => norm_of_coord (by positivity)
    (g := normalize (P g h)) (bound g h))

theorem gainCoord_lin (s t : ℝ) (g h k : Y) (v) :
    gainCoord (s • g + t • h) k v = s*gainCoord g k v + t*gainCoord h k v := by
  unfold gainCoord; rw [cross_lin]; ring

def twiceGain : SourceMap := make_pair gainCoord opCost opCost_nn
  (fun g h => (show Continuous (fun v => W v * crossGain g h v) from
    (by unfold W E; fun_prop : Continuous W).mul (cross_cont g h)).div continuous_bracket
      (fun v => (bracket_pos v).ne'))
  gainCoord_decay gainCoord_norm gainCoord_lin
  (fun s t g h k v => by
    unfold gainCoord; rw [cross_swap k,cross_lin,cross_swap g,cross_swap h]; ring)

def binaryLoss : SourceMap := make_pair lossCoord (2*velocityMass)
  (mul_nonneg (by norm_num) velocityMass_nonneg)
  (fun g h => ((map_continuous g.val).mul (freq_cont h)).div continuous_bracket (fun v => (bracket_pos v).ne'))
  lossCoord_decay
  (fun g h v => (lossCoord_le g h v).trans (by
    linarith only [mul_le_mul_of_nonneg_right (coord_le g v) (mul_nonneg velocityMass_nonneg (norm_nonneg h))]))
  (fun s t g h k v => by simp only [lossCoord,weighted_smul,weighted_add]; ring)
  (fun s t g h k v => by unfold lossCoord; rw [freq_linear]; ring)

def binaryGain : SourceMap := (1/2:ℝ) • twiceGain
def collisionForm : SourceMap := binaryGain - binaryLoss
def linearSource : SourceMap := twiceGain - binaryLoss

theorem collisionForm_eq (g : Y) (v : V) :
    source (collisionForm g g) v = velocityQ (phys g) v := by
  change ((1/2)*gainCoord g g v - lossCoord g g v) * bracket v / W v = _
  rw [gainCoord,lossCoord,cross_diag,← weighted_phys,velocityQ]
  have := W_pos v; have := bracket_pos v; field_simp

theorem linearSource_eq (g h : Y) (v : V) :
    (linearSource g h).val v = W v * linearPart (phys g) (phys h) v / bracket v := by
  change gainCoord g h v - lossCoord g h v = _
  rw [gainCoord,lossCoord,← weighted_phys,crossGain,linearPart]
  ring

theorem linearSource_derivative (g h : Y) :
    collisionForm g h + collisionForm h g = linearSource g h - binaryLoss h g := by
  apply weighted_ext
  intro v
  change 1/2*gainCoord g h v - lossCoord g h v + (1/2*gainCoord h g v - lossCoord h g v) =
    gainCoord g h v - lossCoord g h v - lossCoord h g v
  unfold gainCoord; rw [cross_swap g]; ring

theorem hasDeriv_collision (g h : Y) :
    HasDerivAt (fun t : ℝ => collisionForm (g + t • h) (g + t • h))
      (linearSource g h - binaryLoss h g) 0 := by
  have he := (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add g)
  simpa only [one_smul,zero_smul,add_zero,Function.comp_apply,show collisionForm h g + collisionForm g h = _ from (add_comm _ _).trans (linearSource_derivative g h)] using
    ((collisionForm.hasFDerivAt.comp_hasDerivAt _ he).clm_apply he)
end Shock
