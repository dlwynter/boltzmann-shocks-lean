import Shock.Fredholm.BoundedMap
import Shock.Fredholm.SonicUniqueness

/-! Both directions of the bounded residual equation. The stationary
product derivative is taken in the source norm, including grazing. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma resolve_free (V P : G →L[ℝ] X) (hp : P.IsInvertible)
    (C : Endomorphism X) (v e q : X) :
    v + V (P.inverse (C v + e - q)) = 0 ↔
      ∃ h : G, V h = v ∧ (P + C.comp V) h = q - e := by
  constructor
  · intro hv
    let h := -P.inverse (C v + e - q)
    have he : V h = v := by unfold h; rw [map_neg V]; exact (eq_neg_of_add_eq_zero_left hv).symm
    refine ⟨h,he,?_⟩
    change P h + C (V h) = _
    rw [he,show P h = -(C v + e - q) by unfold h; rw [map_neg P,hp.self_apply_inverse]]
    abel
  · rintro ⟨h,rfl,hh⟩
    change P h + C (V h) = _ at hh
    have he : C (V h) + e - q = -P h := by
      rw [eq_sub_of_add_eq hh]
      abel
    rw [he,map_neg P.inverse,hp.inverse_apply_self,map_neg V,add_neg_cancel]

lemma undo_increment (Q : X → X) (B : X →L[ℝ] Endomorphism X)
    (he : ∀ x y, B x y = Q (x+y)-Q x-Q y) (x y r : X) :
    Q (x+y) - (Q x + r) = Q y - r - (0 - B x y) := by rw [he]; abel
end

theorem Phi_graph (b : Lifting) (z : State) :
    Phi b z = 0 ↔ ∃ h : KineticDomain, position h = z.2 ∧
      kinetic (shockField b (basePath z.1)) h = pathQ (position h) - baseError z.1 ∧
      phaseOnGraph h = 0 := by
  have hr := resolve_free (G := KineticDomain) (X := KineticPath) position freeGraph
    free_inverse (baseCorrection b z.1) z.2 (baseError z.1) (pathQ z.2)
  constructor
  · intro he
    obtain ⟨h,hv,hd⟩ := hr.mp (congrArg Prod.fst he)
    refine ⟨h,hv,?_,?_⟩
    · rw [kinetic_split,hv]
      exact hd
    exact (congrArg phase hv).trans (congrArg Prod.snd he)
  · rintro ⟨h,hv,hd,hp⟩
    refine Prod.ext (hr.mpr ⟨h,hv,?_⟩) ((congrArg phase hv).symm.trans hp)
    rw [kinetic_split,hv] at hd
    exact hd

lemma reconstruct_ends (z : State) :
    Tendsto (reconstruct z) atBot (𝓝 (upstream z.1).M) ∧
    Tendsto (reconstruct z) atTop (𝓝 (rightGas z.1).M) := by
  obtain ⟨hl,hr,_⟩ := reference_admissible zero_lt_one z.1
  exact add_ends (X := Velocity) hl hr z.2

lemma deviation_flux {z : State} (hm : 1 < z.1) (hf : stationary (reconstruct z)) (x : ℝ) :
    flux (z.2 x) = 0 := by
  have he := stationary_flux hf (reconstruct_ends z).1 x
  change flux (reference 1 z.1 x + z.2 x) = _ at he
  rw [map_add flux,reference_flux 1 hm] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem deviation_graph (b : Lifting) {z : State} (hm : 1 < z.1)
    (hf : stationary (reconstruct z)) :
    ∃ h : KineticDomain, position h = z.2 ∧
      kinetic (shockField b (basePath z.1)) h = pathQ (position h) - baseError z.1 := by
  let A := shockField b (basePath z.1)
  let r := pathQ z.2 - baseError z.1
  let d := r - mult (Y := Velocity) (Z := Velocity) A z.2
  have hd : (z.2,d) ∈ domainSpace := by
    intro x
    have he := sub_transport (X := Velocity) transport (F := reconstruct z)
      (G := basePath z.1) (hf x) (reference_deriv 1 z.1 x)
    have eq (t : ℝ) : reconstruct z t - basePath z.1 t = z.2 t :=
      add_sub_cancel_left (basePath z.1 t) (z.2 t)
    simp only [eq] at he
    have hx : collision (reconstruct z x) - (collision (basePath z.1 x) + baseError z.1 x) = d x := by
      change collision (basePath z.1 x + z.2 x) - _ = pathQ z.2 x - baseError z.1 x -
        (b (flux (z.2 x)) - L (basePath z.1 x) (z.2 x))
      rw [pathQ_apply,deviation_flux hm hf,map_zero]
      exact undo_increment (X := Velocity) collision L L_expand _ _ _
    change HasDerivAt (fun t => transport (z.2 t)) (d x) x
    rw [← hx]
    exact he
  refine ⟨⟨_,hd⟩,rfl,?_⟩
  change r - mult (Y := Velocity) (Z := Velocity) A z.2 + mult (Y := Velocity) (Z := Velocity) A z.2 = r
  exact sub_add_cancel _ _

theorem Phi_zero (b : Lifting) (hb : ∀ p, moments (b p) = p) {z : State} (hm : 1 < z.1) :
    Phi b z = 0 ↔ signedShock z.1 (reconstruct z) := by
  rw [Phi_graph]
  constructor
  · rintro ⟨h,hv,he,hp⟩
    have ht := perturb_signed b hb zero_lt_one hm h he hp
    rw [hv] at ht
    exact ht
  intro hs
  obtain ⟨h,hv,he⟩ := deviation_graph b hm hs.2.2.1
  refine ⟨h,hv,he,?_⟩
  have hp : density (basePath z.1 0 + z.2 0) = density (basePath z.1 0) :=
    hs.2.2.2.trans (reference_phase 1 z.1).symm
  rw [map_add density] at hp
  change density (position h 0) = 0
  rw [hv]
  exact add_left_cancel (hp.trans (add_zero _).symm)

end Shock.Fredholm
