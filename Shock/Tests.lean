import Shock.Birth
import Shock.Lower
import Shock.Maximum

/-! Individual gain and loss marginals for the cubic test class. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

open OAI.BoltzmannNonuniqueness.CollisionCompactness

def tensorTest (g : Y) (K : V → V → ℝ) (p : V × V) := K p.1 p.2 * phys g p.1 * phys g p.2
def gainTest (φ : V → ℝ) (g : Y) := ∫ v, φ v * GainV (phys g) v
def lossTest (φ : V → ℝ) (g : Y) := ∫ v, φ v * (phys g v * frequency8 (phys g) v)
def changeTest (φ : V → ℝ) (g : Y) := ∫ v, φ v * velocityQ (phys g) v

theorem drop_dummy {α : Type} [MeasureSpace α] [SFinite (volume : Measure α)]
    {f : α → ℝ} (h : Integrable (fun p : X × α => f p.2) (volume.prod volume)) :
    Integrable f ∧ (∫ p : X × α, f p.2 ∂volume.prod volume) = ∫ a, f a := by
  obtain ⟨_,hi⟩ := h.prod_right_ae.exists
  exact ⟨hi,by rw [integral_fun_snd]; simp [Measure.real]⟩

theorem angular_marginal {H : V → V → S → ℝ}
    (hi : Integrable (fun z : CollisionSpace => H z.1.2.1 z.1.2.2 z.2) collisionVol) :
    Integrable (fun p : V × V => ∫ n, H p.1 p.2 n ∂sphereArea) ∧
    (∫ z : CollisionSpace, H z.1.2.1 z.1.2.2 z.2 ∂collisionVol) =
      ∫ p : V × V, ∫ n, H p.1 p.2 n ∂sphereArea := by
  rw [collisionVol] at hi
  rw [collisionVol,integral_prod _ hi]
  exact drop_dummy (f := fun p : V × V => ∫ n, H p.1 p.2 n ∂sphereArea) hi.integral_prod_left

variable {φ : V → ℝ} {C : ℝ}

theorem Cubic.gain (h : Cubic φ C) (g : Y) :
    Integrable (fun v => φ v * GainV (phys g) v) ∧ Integrable (tensorTest g (birth φ)) ∧
    gainTest φ g = ∫ p, tensorTest g (birth φ) p := by
  let f := extendV (phys g)
  let ψ := extendV φ
  have hm : Measurable f := (phys_continuous g).measurable.comp measurable_snd
  let B := testRate ψ (postRate f)
  have hj : Integrable B collisionVol :=
    h.test_rate ((preRate_measurable hm).comp scatterTriple_measurable) (pairWeight_post g)
  have hp := collision_test_marginal (μ := (volume : Measure X)) (postRate f) ψ hj
  have hx : Integrable (fun z => ψ z * gainDensity f z) phaseVol := hp.1
  have ht : (fun z : HardSpheres.Z => φ z.2 * GainV (phys g) z.2) =
      (fun z => ψ z * gainDensity f z / (2*Real.pi)) := by
    ext z
    change φ z.2 * HardSpheres.gain f z = _
    rw [gain_eq_upstream,← mul_div_assoc]; rfl
  have hk : Integrable (fun z : HardSpheres.Z => φ z.2 * GainV (phys g) z.2) phaseVol := by
    rw [ht]; exact hx.div_const _
  obtain ⟨hg,hr⟩ := drop_dummy (f := fun v => φ v * GainV (phys g) v) hk
  let H (v w : V) (n : S) := collisionKernel v w n * φ (scatterLeft v w n) * phys g v * phys g w /
    (2*Real.pi)
  have he : (fun z : CollisionSpace => H z.1.2.1 z.1.2.2 z.2) =
      (fun z => (B ∘ scatterTriple) z / (2*Real.pi)) := by
    ext z
    simp only [Function.comp_apply,B,testRate,postRate_scatter_full]
    change _ = φ (scatterLeft z.1.2.1 z.1.2.2 z.2) * preRate f z / _
    unfold H preRate f extendV
    ring
  have hs := scatterTriple_measurePreserving (volume : Measure X)
  have ha := angular_marginal (H := H) (by rw [he]; exact (hs.integrable_comp_of_integrable hj).div_const _)
  have hl : (fun p : V × V => ∫ n, H p.1 p.2 n ∂sphereArea) = tensorTest g (birth φ) := by
    ext p
    unfold H tensorTest birth
    rw [integral_div,integral_mul_const,integral_mul_const]; ring
  rw [hl,he] at ha
  refine ⟨hg,ha.1,?_⟩
  rw [gainTest,← hr,ht,integral_div,← ha.2,integral_div]
  exact congrArg (· / (2*Real.pi)) (hp.2.trans
    (hs.integral_comp scatterTripleEquiv.measurableEmbedding B).symm)

theorem Cubic.loss (h : Cubic φ C) (g : Y) :
    Integrable (fun v => φ v * (phys g v * frequency8 (phys g) v)) := by
  let f := extendV (phys g)
  let ψ := extendV φ
  have hm : Measurable f := (phys_continuous g).measurable.comp measurable_snd
  have hi := h.test_rate (preRate_measurable hm) (pairWeight_pre g)
  have hp := collision_test_marginal (μ := (volume : Measure X)) (preRate f) ψ hi
  have hx : Integrable (fun z => ψ z * lossDensity f z) phaseVol := hp.1
  have ht : (fun z : HardSpheres.Z => φ z.2 * (phys g z.2 * frequency8 (phys g) z.2)) =
      (fun z => ψ z * lossDensity f z / (2*Real.pi)) := by
    ext z
    have hg : HardSpheres.loss f z = phys g z.2 * frequency8 (phys g) z.2 :=
      loss_eq_frequency _ _ (loss_integrable g _)
    rw [← hg,loss_eq_upstream,← mul_div_assoc]; rfl
  exact (drop_dummy (f := fun v => φ v * (phys g v * frequency8 (phys g) v))
    (by rw [ht]; exact hx.div_const _)).1

theorem Cubic.change (h : Cubic φ C) (g : Y) :
    changeTest φ g = gainTest φ g - lossTest φ g := by
  unfold changeTest gainTest lossTest velocityQ
  simp_rw [mul_sub]
  exact integral_sub (h.gain g).1 (h.loss g)


def death (φ : V → ℝ) (v w : V) := φ v * ‖v-w‖

theorem Cubic.death (h : Cubic φ C) (g : Y) :
    Integrable (tensorTest g (Shock.death φ)) ∧
    lossTest φ g = ∫ p, tensorTest g (Shock.death φ) p := by
  have hm : Measurable (extendV (phys g)) := (phys_continuous g).measurable.comp measurable_snd
  have hi := h.test_rate (preRate_measurable hm) (pairWeight_pre g)
  have hj := angular_marginal (H := fun v w n => φ v * (collisionKernel v w n * phys g v *
    phys g w)) hi
  have he : Integrable (tensorTest g (Shock.death φ)) := by
    apply (hj.1.div_const (2*Real.pi)).congr
    filter_upwards [] with p
    rw [integral_const_mul,integral_mul_const,integral_mul_const,integral_collisionKernel_sphereArea]
    unfold tensorTest Shock.death
    field_simp
  refine ⟨he,?_⟩
  rw [Measure.volume_eq_prod] at he
  rw [Measure.volume_eq_prod,integral_prod _ he]
  apply integral_congr_ae
  filter_upwards [] with v
  change φ v * (phys g v * ∫ w, ‖v-w‖ * phys g w) = _
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [tensorTest,Shock.death]
  ring

theorem tensorTest.swap (g : Y) (K : V → V → ℝ) (hi : Integrable (tensorTest g K)) :
    Integrable (tensorTest g (flip K)) ∧
    (∫ p, tensorTest g (flip K) p) = ∫ p, tensorTest g K p := by
  rw [Measure.volume_eq_prod] at *
  have he : tensorTest g (flip K) = fun p => tensorTest g K p.swap := by
    ext p
    simp only [tensorTest,flip,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [he]
  exact ⟨hi.swap,integral_prod_swap _⟩

theorem tensorTest.prod (g : Y) {f h : V → ℝ}
    (hi : Integrable (fun v => f v * phys g v))
    (hj : Integrable (fun v => h v * phys g v)) :
    Integrable (tensorTest g (fun v w => f v * h w)) ∧
    (∫ p, tensorTest g (fun v w => f v * h w) p) =
      (∫ v, f v * phys g v) * ∫ w, h w * phys g w := by
  have he : tensorTest g (fun v w => f v * h w) =
      fun p => (f p.1 * phys g p.1) * (h p.2 * phys g p.2) := by
    ext; unfold tensorTest; ring
  rw [he,Measure.volume_eq_prod]
  exact ⟨hi.mul_prod hj,integral_prod_mul (fun v => f v * phys g v) (fun v => h v * phys g v)⟩

theorem tensorTest.sum (g : Y) {k : ℕ} (hk : k ≤ 4) :
    Integrable (tensorTest g (fun v w => ‖v‖^k + ‖w‖^k)) ∧
    (∫ p, tensorTest g (fun v w => ‖v‖^k + ‖w‖^k) p) = 2 * density g * moment k g := by
  have hi : Integrable (fun v => 1 * phys g v) := by simpa using mass_integrable g
  have hj := moment_integrable k hk g
  have h₁ := tensorTest.prod g hi hj
  have h₂ := tensorTest.prod g hj hi
  have he : tensorTest g (fun v w => ‖v‖^k + ‖w‖^k) =
      tensorTest g (fun v w => 1 * ‖w‖^k) + tensorTest g (fun v w => ‖v‖^k * 1) := by
    ext; simp only [Pi.add_apply,tensorTest]; ring
  rw [he,integral_add' h₁.1 h₂.1,h₁.2,h₂.2]
  exact ⟨h₁.1.add h₂.1,by simp only [one_mul,density,moment]; ring⟩

theorem Cubic.birth_le (h : Cubic φ C) {g : Y} (hn : ∀ v, 0 ≤ phys g v)
    {k : ℕ} (hk : k ≤ 4) {A : ℝ}
    (hp : ∀ v w, birth φ v w ≤ A * (‖v‖^k + ‖w‖^k)) :
    gainTest φ g ≤ A * (2 * density g * moment k g) := by
  have hi := tensorTest.sum g hk
  rw [(h.gain g).2.2,← hi.2,← integral_const_mul]
  apply integral_mono (h.gain g).2.1 (hi.1.const_mul A)
  intro p
  unfold tensorTest
  linarith only [mul_le_mul_of_nonneg_right (hp p.1 p.2) (mul_nonneg (hn p.1) (hn p.2))]

end Shock
