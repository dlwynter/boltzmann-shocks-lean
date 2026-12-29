import Shock.Fredholm.Lift

/-! Exchange of incoming particles and reversal of a collision. -/
noncomputable section
open MeasureTheory HardSpheres Filter
open OAI.BoltzmannNonuniqueness (scatterPair scatterPair_involutive scatterPair_measurePreserving
  scatterLeft scatterRight scatterLeft_swap scatterRight_swap normalComponent collisionKernel
  collisionKernel_scatter sphereArea)
namespace Shock.Fredholm

abbrev Event := (V × V) × S
abbrev eventVol : Measure Event := ((volume : Measure V).prod volume).prod sphereArea
local instance : sphereArea.IsOpenPosMeasure := by unfold sphereArea; infer_instance

lemma event_support : eventVol.IsOpenPosMeasure := by
  unfold eventVol
  exact Measure.prod.instIsOpenPosMeasure

def rev (z : Event) : Event := (scatterPair z.2 z.1,z.2)
def swap (z : Event) : Event := (z.1.swap,z.2)
def impact (z : Event) := rate z.1.1 (z.1.2,z.2)
def jump (G : Event → ℝ) (z : Event) :=
  G (rev z) + G (swap (rev z)) - G z - G (swap z)

@[fun_prop] lemma rev_cont : Continuous rev := by
  unfold rev scatterPair scatterLeft scatterRight normalComponent
  fun_prop
@[fun_prop] lemma swap_cont : Continuous swap := by unfold swap; fun_prop
@[fun_prop] lemma impact_cont : Continuous impact := by
  unfold impact rate collisionKernel normalComponent
  fun_prop
@[fun_prop] lemma jump_cont {G : Event → ℝ} (h : Continuous G) : Continuous (jump G) := by
  unfold jump
  fun_prop

lemma impact_nn (z : Event) : 0 ≤ impact z := rate_nonneg _ _

@[simp] lemma rev_rev (z : Event) : rev (rev z) = z :=
  Prod.ext (scatterPair_involutive _ (mem_sphere_zero_iff_norm.mp z.2.property) z.1) rfl
@[simp] lemma swap_swap (z : Event) : swap (swap z) = z := rfl

lemma rev_swap (z : Event) : rev (swap z) = swap (rev z) :=
  Prod.ext (Prod.ext (scatterLeft_swap _ _ _) (scatterRight_swap _ _ _)) rfl

lemma impact_rev (z : Event) : impact (rev z) = impact z := by
  unfold impact rate rev scatterPair
  simp only [collisionKernel_scatter _ _ _ (mem_sphere_zero_iff_norm.mp z.2.property)]

lemma impact_swap (z : Event) : impact (swap z) = impact z := by
  simp only [impact,swap,rate,Prod.fst_swap,Prod.snd_swap,collisionKernel,normalComponent]
  rw [← neg_sub z.1.1,inner_neg_left,abs_neg]

lemma jump_rev (G : Event → ℝ) (z : Event) : jump G (rev z) = -jump G z := by
  simp only [jump,rev_rev]
  ring
lemma jump_swap (G : Event → ℝ) (z : Event) : jump G (swap z) = jump G z := by
  simp only [jump,rev_swap,swap_swap]
  ring

lemma swap_preserving : MeasurePreserving swap eventVol eventVol :=
  Measure.measurePreserving_swap.prod (MeasurePreserving.id sphereArea)

lemma rev_preserving : MeasurePreserving rev eventVol eventVol := by
  have h := (MeasurePreserving.id sphereArea).skew_product
    (μc := (volume : Measure V).prod (volume : Measure V)) (μd := (volume : Measure V).prod (volume : Measure V))
    (g := fun n : S => scatterPair n.val)
    (by unfold Function.uncurry scatterPair scatterLeft scatterRight normalComponent; fun_prop)
    (Eventually.of_forall fun n => (scatterPair_measurePreserving _
      (mem_sphere_zero_iff_norm.mp n.property)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

lemma integral_swap (F : Event → ℝ) :
    (∫ z, F (swap z) ∂eventVol) = ∫ z, F z ∂eventVol :=
  swap_preserving.integral_comp
    (swap_cont.measurableEmbedding (Function.Involutive.injective swap_swap)) F

lemma integral_rev (F : Event → ℝ) :
    (∫ z, F (rev z) ∂eventVol) = ∫ z, F z ∂eventVol :=
  rev_preserving.integral_comp
    (rev_cont.measurableEmbedding (Function.Involutive.injective rev_rev)) F

lemma event_fubini (F : Event → ℝ) (hi : Integrable F eventVol) :
    (∫ z, F z ∂eventVol) = ∫ v, ∫ p : V × S, F ((v,p.1),p.2) ∂pairVol := by
  have hm := (measurePreserving_prodAssoc (volume : Measure V) (volume : Measure V) sphereArea).symm
  exact (hm.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding F).symm.trans
    (integral_prod _ (hm.integrable_comp_of_integrable hi))

/-- Polarized dissipation identity, including integrability of its left side. -/
theorem exchange_integral (K G : Event → ℝ)
    (hr : ∀ z, K (rev z) = -K z) (hs : ∀ z, K (swap z) = K z)
    (hi : Integrable (fun z => K z * G z) eventVol) :
    Integrable (fun z => K z * jump G z) eventVol ∧
    (∫ z, K z * jump G z ∂eventVol) = -4 * ∫ z, K z * G z ∂eventVol := by
  let f := fun z => K z * G z
  have ha : Integrable (fun z => f (swap z)) eventVol :=
    swap_preserving.integrable_comp_of_integrable hi
  have hb : Integrable (fun z => f (rev z)) eventVol :=
    rev_preserving.integrable_comp_of_integrable hi
  have hc : Integrable (fun z => f (swap (rev z))) eventVol :=
    rev_preserving.integrable_comp_of_integrable ha
  have he (z : Event) : K z * jump G z =
      -f (rev z) - f (swap (rev z)) - f z - f (swap z) := by
    simp only [jump,f,hs,hr]
    ring
  simp_rw [he]
  refine ⟨((hb.neg.sub hc).sub hi).sub ha,?_⟩
  refine (integral_sub ((hb.neg.sub hc).sub hi) ha).trans ?_
  rw [integral_sub' (hb.neg.sub hc) hi,integral_sub' hb.neg hc ]
  simp only [Pi.neg_apply]
  rw [integral_neg,
    integral_rev f,integral_rev (fun z => f (swap z)),integral_swap]
  unfold f
  ring

end Shock.Fredholm
