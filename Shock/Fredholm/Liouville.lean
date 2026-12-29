import Shock.Fredholm.Rigidity
import Shock.Fredholm.Border

/-! The uncorrected and flux-corrected Maxwellian Liouville theorems. -/
noncomputable section
open HardSpheres Filter Topology
open OAI.BoltzmannNonuniqueness (scatterLeft scatterRight)
open scoped RealInnerProductSpace
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma polynomial_invariant (p : Moments) : Invariant (polynomial p) := by
  intro v w n
  have he := scatter_E v w n
  unfold E at he
  have ha : axial (scatterLeft v w n) + axial (scatterRight v w n) = axial v + axial w := by
    simp only [← inner_normal,scatterLeft,scatterRight,inner_sub_right,inner_add_right]
    ring
  have hx (i : Fin 3) : scatterLeft v w n i + scatterRight v w n i = v i + w i := by
    simp only [scatterLeft,scatterRight,PiLp.sub_apply,PiLp.add_apply]
    ring
  unfold polynomial
  linarith only [congrArg (p.2.2.1 * ·) he,congrArg (p.2.1 * ·) ha,
    congrArg (p.2.2.2.1 * ·) (hx 0),congrArg (p.2.2.2.2 * ·) (hx 1)]

namespace Gas
variable (m : Gas)

lemma ratio_tangent (p : Moments) : m.ratio (m.tangent p) = polynomial p := by
  funext v
  rw [ratio,tangent_apply,mul_div_cancel_left₀ _ (m.positive v).ne']

theorem L_tangent (p : Moments) : L m.M (m.tangent p) = 0 :=
  m.L_zero_of_invariant (by rw [m.ratio_tangent]; exact polynomial_invariant p)

theorem kernel_tangent (f : Velocity) :
    L m.M f = 0 ↔ ∃ p : Moments, f = m.tangent p := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := invariant_polynomial (m.ratio f) (m.ratio_cont f)
      ((m.kernel_invariant f).mp h)
    exact ⟨p,physical_ext fun v => by rw [← m.ratio_apply f v,hp,m.tangent_apply]⟩
  rintro ⟨p,rfl⟩
  exact m.L_tangent p

theorem tangent_injective : Function.Injective m.tangent := by
  intro p q hh
  apply sub_eq_zero.mp
  apply m.moment_injective
  change moments (m.tangentMap (p-q)) = 0
  rw [map_sub]
  change moments (m.tangent p - m.tangent q) = 0
  rw [moments_sub,hh,sub_self]

def kernelEquiv : Moments ≃ₗ[ℝ] (L m.M).ker :=
  LinearEquiv.ofBijective
    (m.tangentMap.codRestrict (L m.M).ker (fun p => m.L_tangent p))
    ⟨fun _ _ h => m.tangent_injective (congrArg Subtype.val h),fun f => by
      obtain ⟨p,hp⟩ := (m.kernel_tangent f.val).mp f.property
      exact ⟨p,Subtype.ext hp.symm⟩⟩

theorem kernel_dimension : Module.finrank ℝ (L m.M).ker = 5 := by
  rw [← m.kernelEquiv.finrank_eq]
  simp [Moments,Module.finrank_prod]

theorem liouville (h : BVelocity) :
    (∀ t, HasDerivAt (fun s => transport (h s)) (L m.M (h t)) t) ↔
    ∃ p : Moments, ∀ x, h x = m.tangent p := by
  change m.Solution h ↔ _
  constructor
  · intro he
    obtain ⟨p,hp⟩ := (m.kernel_tangent (h 0)).mp (m.L_zero_of_invariant (he.invariant 0))
    exact ⟨p,fun x => (he.constant x 0).trans hp⟩
  rintro ⟨p,hp⟩ x
  simp only [hp,L_tangent]
  exact hasDerivAt_const x (transport (m.tangent p))

theorem corrected_liouville (b : Lifting) (hb : ∀ p, moments (b p) = p) (h : BVelocity) :
    Entire (Y := Velocity) (Z := Velocity) transport (coefficient b m.M) h ↔
    ∃ p : Moments, flux (m.tangent p) = 0 ∧ ∀ x, h x = m.tangent p := by
  rw [corrected_equation b hb,m.liouville]
  constructor
  · rintro ⟨hz,p,hp⟩
    exact ⟨p,by rw [← hp 0]; exact hz 0,hp⟩
  rintro ⟨p,hp,hh⟩
  exact ⟨fun x => by rw [hh,hp],p,hh⟩

theorem obstruction_with_phase (b : Lifting) (hb : ∀ p, moments (b p) = p)
    {p : Moments} (hp : p ≠ 0) (hn : flux (m.tangent p) = 0)
    {A : KineticField} {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)
    (hA : Tendsto A l (𝓝 (coefficient b m.M))) :
    ¬ ((kinetic A).prod phaseOnGraph).IsFredholm := by
  let h : BVelocity := BoundedContinuousFunction.const ℝ (m.tangent p)
  apply bad_end_with_phase hl hA ((m.corrected_liouville b hb h).mpr ⟨p,hn,fun _ => rfl⟩)
  intro he
  apply hp
  apply m.tangent_injective
  have hz : m.tangent p = 0 := congrArg (fun u : BVelocity => u 0) he
  exact hz.trans (map_zero m.tangentMap).symm

end Gas
end Shock.Fredholm
