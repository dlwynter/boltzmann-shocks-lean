import Shock.Spatial.Inverse
import Shock.Fredholm.Translation

/-! Weighted differences of translates on the graph of full-space transport.
The transport multiplier is injective by continuity through the grazing plane. -/

noncomputable section
open Filter Topology Set Shock.Fredholm
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def Akin : KineticDomain →L[ℝ] KineticPath :=
  (mult (frozenOp transport)).comp position

lemma Akin_injective : Function.Injective Akin := by
  intro g h he
  apply position_injective
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact transport_injective (congrArg (fun f : KineticPath => f x) he)

theorem kinetic_shift {m : ℝ} (hm : 1 < m) (b : Lifting)
    (hb : ∀ p, moments (b p) = p) (F : BVelocity)
    (hF : Admissible F (upstream m).M (downstream m hm.le).M)
    (D : KineticPath →L[ℝ] KineticPath)
    (Q : KineticDomain →L[ℝ] KineticDomain →L[ℝ] KineticPath)
    (P : KineticDomain → KineticPath) (hP : ContDiff ℝ ∞ P)
    (u : ℝ → KineticDomain) (hc : Continuous u) (hu : u 0 = 0)
    (he : ∀ t, kinetic (shockField b F) (u t) = Q (u t) (u t) + D (Akin (u t)))
    (ha : ∀ t, HasDerivAt (Akin ∘ u) (P (u t)) t) :
    ContDiffAt ℝ ∞ u 0 :=
  smooth_shift (X := KineticDomain) (Y := KineticPath)
    (kinetic (shockField b F)) Akin D (full_line_fredholm m hm b hb F hF)
    Akin_injective Q P hP u hc hu he ha

set_option maxHeartbeats 800000
open MeasureTheory

theorem path_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : ℝ → C₀(ℝ,E)) (hc : Continuous g)
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
    HasDerivAt f (g t) t := by
  have he : f = fun y => (∫ s in (0:ℝ)..y, g s) + f 0 := by
    funext y
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change f y x = eval x (∫ s in (0:ℝ)..y, g s) + f 0 x
    rw [← (eval x).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    change f y x = (∫ s in (0:ℝ)..y, g s x) + f 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => f s x) (fun s _ => hd s x)
        (((eval x).continuous.comp hc).intervalIntegrable _ _),sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

lemma shift_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : C₀(ℝ,E)) :
    Continuous (fun t => shift t g) := by
  apply (Metric.uniformContinuous_iff.mpr ?_).continuous
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous g) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun x y h => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (sup_le (half_pos hε).le fun t => ?_) (half_lt_self hε)
  change ‖g (t+x) - g (t+y)‖ ≤ ε/2
  rw [← dist_eq_norm]
  exact (hd (by simpa using h)).le

def scal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ →ᵇ ℝ) :
    C₀(ℝ,E) →L[ℝ] C₀(ℝ,E) :=
  mult ((ContinuousLinearMap.lsmul ℝ (E := E) ℝ).compLeftContinuousBounded ℝ r)

def pairQ (r : ℝ →ᵇ ℝ) :
    KineticDomain →L[ℝ] KineticDomain →L[ℝ] KineticPath :=
  (1/2:ℝ) • (((pathB.comp ((scal r).comp position)).flip.comp position).flip)

lemma pairQ_eq (r : ℝ →ᵇ ℝ) (u : KineticDomain) (x : ℝ) :
    pairQ r u u x = (1/2:ℝ) • L (r x • position u x) (position u x) := by rfl

lemma quad_inc (f g : Velocity) (w r : ℝ) (hr : r * w = 1) :
    L f (w • (g-f)) + (1/2:ℝ) • L (r • w • (g-f)) (w • (g-f)) =
      w • (collision g - collision f) := by
  rw [smul_smul,hr,one_smul,map_smul (L f),map_smul (L (g-f)),smul_comm (1/2:ℝ) w,
      L_diag,smul_smul (1/2:ℝ) (2:ℝ),show (1/2:ℝ)*2 = 1 by norm_num,one_smul,← smul_add,L_expand,
      show f+(g-f)=g from add_sub_cancel f g,sub_add_cancel (collision g - collision f) (collision (g-f))]
end SpatialRegularity
end

/-! ## The translation equation on the graph of transport -/

noncomputable section
open Filter Topology Set MeasureTheory Shock.Fredholm
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

lemma smooth_weighted_orbit {m : ℝ} (hm : 1 < m) (F : BVelocity) (hF : shock m F)
    (w : ℝ → ℝ) (d r : ℝ →ᵇ ℝ) (hr : ∀ x, r x * w x = 1)
    (hd : ∀ x, HasDerivAt w (d x * w x) x)
    (z : ℝ → KineticPath) (hc : Continuous z)
    (hz : ∀ t x, z t x = w x • (F (x+t) - F x))
    (G : KineticPath) (hG : ∀ x, G x = w x • collision (F x)) :
    ContDiffAt ℝ ∞ z 0 := by
  let b := sonic.liftMoments
  have hf : stationary F := hF.1.2.2.1
  let R := fun t => pathL F (z t) + (1/2:ℝ) • pathB (scal r (z t)) (z t)
  have hR : Continuous R := ((pathL F).continuous.comp hc).add
    ((continuous_const (y := (1/2:ℝ))).smul ((pathB.continuous.comp ((scal r).continuous.comp hc)).clm_apply hc))
  have eR (t x : ℝ) : R t x = w x • (collision (F (x+t)) - collision (F x)) := by
    change L (F x) (z t x) + (1/2:ℝ) • L (r x • z t x) (z t x) = _
    rw [hz]
    exact quad_inc _ _ _ _ (hr x)
  let T := mult (frozenOp transport)
  let v := fun t => R t + scal d (T (z t))
  have hv : Continuous v := hR.add ((scal d).continuous.comp (T.continuous.comp hc))
  have hi (t : ℝ) : (z t, v t) ∈ domainSpace := by
    intro x
    have h := (hd x).smul ((shift_deriv transport collision F t hf x).sub (hf x))
    change HasDerivAt (fun y => transport (z t y)) (R t x + d x • transport (z t x)) x
    simp only [hz, map_smul transport, map_sub transport, eR]
    rw [smul_smul]
    exact h
  let u : ℝ → KineticDomain := fun t => ⟨_,hi t⟩
  have hu : Continuous u := (hc.prodMk hv).subtype_mk hi
  have h0 : u 0 = 0 := by
    apply position_injective
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change z 0 x = 0
    rw [hz,add_zero,sub_self (F x),show w x • (0:Velocity) = 0 from smul_zero _]
  let P := fun y : KineticDomain => G + (derivative - (scal d).comp Akin) y
  have hp : ContDiff ℝ ∞ P :=
    contDiff_const.add (derivative - (scal d).comp Akin).contDiff
  have ep (t x : ℝ) : P (u t) x = w x • collision (F (x+t)) := by
    change G x + (R t x + d x • transport (z t x) - d x • transport (z t x)) = _
    rw [add_sub_cancel_right (R t x) (d x • transport (z t x)),hG,eR,← smul_add,add_sub_cancel (collision (F x)) (collision (F (x+t)))]
  have ha (t : ℝ) : HasDerivAt (Akin ∘ u) (P (u t)) t := by
    apply path_deriv (E := Velocity) (Akin ∘ u) (P ∘ u) (hp.continuous.comp hu) _ t
    intro s x
    change HasDerivAt (fun l => transport (z l x)) (P (u s) x) s
    simp only [hz, map_smul transport, map_sub transport, ep]
    have h := ((shift_deriv transport collision F x hf s).sub_const (transport (F x))).const_smul (w x)
    simp only [add_comm x]
    exact h
  have he (t : ℝ) : kinetic (shockField b F) (u t) =
      pairQ r (u t) (u t) + scal d (Akin (u t)) := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    have hfl : flux (z t x) = 0 := by
      rw [hz,map_smul flux,map_sub flux,stationary_flux hf hF.1.1,stationary_flux hf hF.1.1,
          sub_self,smul_zero]
    rw [kinetic_apply]
    change (L (F x) (z t x) + (1/2:ℝ) • L (r x • z t x) (z t x) + d x • transport (z t x)) +
      (b (flux (z t x)) - L (F x) (z t x)) = (1/2:ℝ) • L (r x • z t x) (z t x) + d x • transport (z t x)
    rw [hfl,map_zero]
    abel
  have hh := kinetic_shift hm b sonic.lift_apply F (hF.admissible hm)
    (scal d) (pairQ r) P hp u hu h0 he ha
  exact position.contDiff.contDiffAt.comp 0 hh
end SpatialRegularity
end
