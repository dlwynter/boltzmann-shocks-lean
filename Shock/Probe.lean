import Shock.Budget

/-! The entropy penalty for arbitrary measurable two-particle tests in [0,1].
Adapted from the sharing, event and penalty lemmas in the original project. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child child_pair_sum sphereProbability)
open scoped ENNReal
namespace Shock

structure Probe where
  test : V × V → ℝ
  measurable : Measurable test
  bound : ∀ p, test p ∈ Icc (0:ℝ) 1

namespace Probe
variable (P : Probe) {T : ℝ}

def gain (v w : V) := angularCost8 P.test (v,w) / (2*Real.pi)
def loss (v w : V) := ‖v-w‖ * P.test (v,w)
def children (v w : V) (n : S) := P.test (child v w n, child v w (-(n:V)))

theorem children_int (v w : V) (μ : Measure S) [IsFiniteMeasure μ] :
    Integrable (P.children v w) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (P.measurable.comp
    (show Measurable (fun n : S => (child v w n, child v w (-(n:V)))) by
      unfold child; fun_prop)).aestronglyMeasurable ?_
  filter_upwards [] with n
  rw [children,Real.norm_eq_abs,abs_of_nonneg (P.bound _).1]
  exact (P.bound _).2

theorem gain_eq (v w : V) : P.gain v w =
    ‖v-w‖ * ∫ n, P.children v w n ∂sphereProbability := by
  have hb (p) : |P.test p| ≤ 1 := by rw [abs_of_nonneg (P.bound _).1]; exact (P.bound _).2
  have hn (p) := (P.bound p).1
  have he := angular_id8 P.measurable hb hn (v,w)
  have hs (n : S) : v+w-child v w n = child v w (-(n:V)) := by
    rw [← child_pair_sum v w n,add_sub_cancel_left]
  dsimp only at he
  simp_rw [hs] at he
  have ha : 0 ≤ angularCost8 P.test (v,w) :=
    integral_nonneg fun n => mul_nonneg (collisionKernel_nonneg _ _ _) (hn _)
  have hu (n) : 0 ≤ P.children v w n := hn _
  have hx := ofReal_integral_eq_lintegral_ofReal (P.children_int v w sphereArea) (Eventually.of_forall hu)
  unfold children at hx
  unfold children at hu
  rw [← hx] at he
  replace he := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal ha,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (integral_nonneg hu)] at he
  rw [gain,he,sphereProbability,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  unfold children
  norm_num
  ring

def shared (z : CollisionSpace) := P.test (scatterTriple z).1.2
def created (g : Y) (z : CollisionSpace) := P.shared z * incoming g z
def reversed (g : Y) (z : CollisionSpace) := P.shared z * outgoingRate g z
def before (g : Y) (z : CollisionSpace) := P.test z.1.2 * incoming g z

theorem shared_int {f : CollisionSpace → ℝ} (hi : Integrable f collisionVol)
    {r : CollisionSpace → V × V} (hr : Measurable r) :
    Integrable (fun z => P.test (r z) * f z) collisionVol := by
  apply hi.norm.mono' ((P.measurable.comp hr).aestronglyMeasurable.mul
    hi.aestronglyMeasurable)
  filter_upwards [] with z
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_eq_abs,abs_of_nonneg (P.bound _).1]; exact (P.bound _).2)

theorem created_int (g : Y) : Integrable (P.created g) collisionVol :=
  P.shared_int (incoming_int g) (measurable_snd.comp (measurable_fst.comp scatterTriple_measurable))
theorem reversed_int (g : Y) : Integrable (P.reversed g) collisionVol :=
  P.shared_int (outgoing_int g) (measurable_snd.comp (measurable_fst.comp scatterTriple_measurable))
theorem before_int (g : Y) : Integrable (P.before g) collisionVol :=
  P.shared_int (incoming_int g) (measurable_snd.comp measurable_fst)

theorem created_eq (g : Y) :
    Integrable (tensorTest g P.gain) ∧
    (∫ z, P.created g z ∂collisionVol) = ∫ p, tensorTest g P.gain p := by
  let H (v w : V) (n : S) := P.test (scatterPair n (v,w)) *
    (collisionKernel v w n * phys g v * phys g w / (2*Real.pi))
  have hi := angular_marginal (H := H) (P.created_int g)
  have he : (fun p : V × V => ∫ n, H p.1 p.2 n ∂sphereArea) = tensorTest g P.gain := by
    ext p
    have ht (n : S) : H p.1 p.2 n = (collisionKernel p.1 p.2 n * P.test (scatterPair n p)) *
        phys g p.1 * phys g p.2 / (2*Real.pi) := by unfold H; ring
    simp_rw [ht]
    rw [integral_div,integral_mul_const,integral_mul_const]
    change angularCost8 P.test p * phys g p.1 * phys g p.2 / _ = _
    unfold tensorTest gain
    ring
  rw [he] at hi
  exact hi

theorem reversed_eq (g : Y) :
    Integrable (tensorTest g P.loss) ∧
    (∫ z, P.reversed g z ∂collisionVol) = ∫ p, tensorTest g P.loss p := by
  let H (v w : V) (n : S) := P.test (v,w) * (collisionKernel v w n * phys g v * phys g w / (2*Real.pi))
  have hi := angular_marginal (H := H) (P.before_int g)
  have he : (fun p : V × V => ∫ n, H p.1 p.2 n ∂sphereArea) = tensorTest g P.loss := by
    ext p
    unfold H tensorTest loss
    rw [integral_const_mul,integral_div,integral_mul_const,integral_mul_const,integral_collisionKernel_sphereArea]
    field_simp
  rw [he] at hi
  exact ⟨hi.1, ((scatterTriple_measurePreserving (volume : Measure X)).integral_comp
    scatterTripleEquiv.measurableEmbedding (P.before g)).trans hi.2⟩

variable {g : Y}

def odds (T : ℝ) := Real.exp (8*T+1)
theorem odds_pos (T) : 0 < odds T := Real.exp_pos _

private theorem penalty {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    (hs : s ∈ Icc (0:ℝ) 1) :
    T * (s*a - odds T*(s*b)) ≤ 1/4*((a-b)*(Real.log a-Real.log b)) := by
  rcases le_total a (odds T*b) with h|h
  · have hp := (relative_positive ha hb).2
    linarith only [hp,mul_le_mul_of_nonneg_left h (mul_nonneg ht.le hs.1)]
  have hl : 8*T+1 ≤ Real.log a - Real.log b := by
    have hx := Real.log_le_log (mul_pos (odds_pos _) hb) h
    rw [Real.log_mul (odds_pos _).ne' hb.ne',odds,Real.log_exp] at hx
    linarith
  have hx : 2*b ≤ a := (mul_le_mul_of_nonneg_right (show 2 ≤ odds T by
    unfold odds; linarith [Real.add_one_le_exp (8*T+1)]) hb.le).trans h
  have hy : a-b ≥ 0 := by linarith
  have hz : 0 ≤ T * (odds T * (s*b)) := mul_nonneg ht.le
    (mul_nonneg (odds_pos _).le (mul_nonneg hs.1 hb.le))
  linarith only [hz,hy,mul_le_mul_of_nonneg_right hl hy,mul_le_mul_of_nonneg_left hx ht.le,
    mul_le_mul_of_nonneg_right hs.2 (mul_pos ht ha).le]

theorem entropy_penalty (hg : Positive g) (ht : 0 < T) :
    ENNReal.ofReal (T*((∫ z, P.created g z ∂collisionVol) -
      odds T * ∫ z, P.reversed g z ∂collisionVol)) ≤ Shock.dissipation g := by
  let J (z) := T*(P.created g z - odds T * P.reversed g z)
  have hi := P.created_int g
  have hj := (P.reversed_int g).const_mul (odds T)
  have hk : Integrable J collisionVol := (hi.sub hj).const_mul T
  have hp (z) : J z ≤ 1 * entropyJump g z := by
    obtain ⟨a,b,r,ha,hb,hr,h₁,h₂,h₃⟩ := rates hg z
    unfold J created reversed
    rw [h₁,h₂,h₃]
    have hs : P.shared z ∈ Icc (0:ℝ) 1 := P.bound _
    linarith only [mul_le_mul_of_nonneg_left (penalty ha hb ht hs) hr]
  have he := entropy_test hg zero_le_one hk hp
  unfold J at he
  rwa [integral_const_mul,integral_sub hi hj,integral_const_mul,ENNReal.ofReal_one,one_mul] at he

theorem penalty_pair {g : Y} (hg : Positive g) (ht : 0 < T) :
    ENNReal.ofReal (T*((∫ p, tensorTest g P.gain p) -
      odds T * ∫ p, tensorTest g P.loss p)) ≤ Shock.dissipation g := by
  rw [← (P.created_eq g).2,← (P.reversed_eq g).2]
  exact P.entropy_penalty hg ht

end Probe
end Shock
