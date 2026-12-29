import Shock.Fredholm.NegativeContact
import Shock.Fredholm.CompactMinimum

/-! A signed solution with nonnegative limits attains its negative
weighted infimum, if any. At that point the collision term vanishes. -/
noncomputable section
open HardSpheres (V W W_pos)
open Set Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

theorem stationary_min {F : BVelocity} (hF : stationary F) {x : ℝ} {v : V}
    (hm : ∀ t, coord v (F x) ≤ coord v (F t)) : coord v (collision (F x)) = 0 := by
  have hd : HasDerivAt (fun t => drift v * coord v (F t)) (coord v (collision (F x))) x :=
    clm_derivative (Y := Velocity) (Z := ℝ) (coord v) (hF x)
  rcases le_total 0 (drift v) with hv|hv
  · have he : IsLocalMin (fun t => drift v * coord v (F t)) x :=
      Eventually.of_forall fun t => mul_le_mul_of_nonneg_left (hm t) hv
    exact he.hasDerivAt_eq_zero hd
  have he : IsLocalMax (fun t => drift v * coord v (F t)) x :=
    Eventually.of_forall fun t => mul_le_mul_of_nonpos_left (hm t) hv
  exact he.hasDerivAt_eq_zero hd

theorem negative_minimum {F : BVelocity} {m : ℝ} (hF : signedShock m F)
    (hn : ¬ ∀ x, Nonnegative (F x)) :
    ∃ x v, coord v (F x) < 0 ∧ coord v (collision (F x)) = 0 ∧
      ∀ w, coord v (F x) ≤ coord w (F x) := by
  obtain ⟨K,hk,ha,hp⟩ := ends_envelope (X := Velocity) F
    (fun f => Nonnegative f ∨ f ∈ range F) hF.1 hF.2.1
    (.inl (upstream m).active.1) (.inl (rightGas m).active.1) (fun _ => .inr (mem_range_self _))
  unfold Nonnegative at hn
  push Not at hn
  obtain ⟨t,u,hu⟩ := hn
  have hh : coord u (F t) < 0 := by
    rw [coord_physical]; exact mul_neg_of_pos_of_neg (W_pos _) hu
  obtain ⟨f,hf,v,hv,he⟩ := compact_minimum hk (hp t) hh
  obtain ⟨x,rfl⟩ := (ha f hf).resolve_left (fun h => hv.not_ge (coord_nonneg v h))
  exact ⟨x,v,hv,stationary_min hF.2.2.1 (fun t => he _ (hp t) v),he _ hf⟩

end Shock.Fredholm
