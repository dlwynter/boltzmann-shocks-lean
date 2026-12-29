import Shock.Fredholm.Physical

/-! The sonic basepoint, existence of a
midpoint translate, and exhaustive uniqueness up to translation.
The midpoint need not be a priori unique. -/
noncomputable section
open Filter Topology MeasureTheory
open HardSpheres (axial V velocityQ)
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

theorem sonic_shock : shock 1 (fixed sonic.M) := by
  rw [shock,signedShock,centered,right_one]
  refine ⟨⟨tendsto_const_nhds,tendsto_const_nhds,?_,?_⟩,fun _ v =>
    (sonic.strictlyPositive v).le⟩
  · intro x
    change HasDerivAt (fun _ : ℝ => transport sonic.M) (collision sonic.M) x
    rw [sonic.equilibrium]
    exact hasDerivAt_const x (transport sonic.M)
  · change density sonic.M = (density sonic.M + density sonic.M)/2
    ring

lemma end_density_lt {m : ℝ} (hm : 1 < m) :
    density (upstream m).M < density (rightGas m).M := by
  rw [Gas.physical_density,Gas.physical_density,rightGas_eq hm.le,upstream,downstream,
    normalized_mass,normalized_mass,downstreamDensity,lt_div_iff₀ (by positivity)]
  nlinarith

lemma midpoint_exists {m : ℝ} (hm : 1 < m) {F : BVelocity}
    (hl : Tendsto F atBot (𝓝 (upstream m).M)) (hr : Tendsto F atTop (𝓝 (rightGas m).M)) :
    ∃ t, density (F t) = (density (upstream m).M + density (rightGas m).M)/2 := by
  have hd := end_density_lt hm
  let c := (density (upstream m).M + density (rightGas m).M)/2
  obtain ⟨x,hx⟩ := (((density.continuous.tendsto _).comp hl).eventually
    (gt_mem_nhds (show density (upstream m).M < c by unfold c; linarith))).exists
  obtain ⟨y,hy⟩ := (((density.continuous.tendsto _).comp hr).eventually
    (lt_mem_nhds (show c < density (rightGas m).M by unfold c; linarith))).exists
  exact intermediate_value_univ x y (density.continuous.comp F.continuous) ⟨hx.le,hy.le⟩

def translateProfile (F : BVelocity) (s : ℝ) : BVelocity :=
  F.compContinuous ⟨fun t => t+s,continuous_id.add continuous_const⟩

lemma shift_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T Q : X → X) (F : BPath X) (s : ℝ)
    (he : ∀ x, HasDerivAt (fun t => T (F t)) (Q (F x)) x) :
    ∀ x, HasDerivAt (fun t => T (F (t+s))) (Q (F (x+s))) x :=
  fun x => (he (x+s)).comp_add_const x s

theorem phase_translate {m : ℝ} (hm : 1 < m) {F : BVelocity}
    (hl : Tendsto F atBot (𝓝 (upstream m).M)) (hr : Tendsto F atTop (𝓝 (rightGas m).M))
    (he : stationary F) (hp : ∀ x, Nonnegative (F x)) :
    ∃ s : ℝ, shock m (translateProfile F s) := by
  obtain ⟨s,hs⟩ := midpoint_exists hm hl hr
  refine ⟨s,⟨⟨hl.comp (tendsto_atBot_add_const_right atBot s tendsto_id),
    hr.comp (tendsto_atTop_add_const_right atTop s tendsto_id),
    ?_,?_⟩,fun x => hp (x+s)⟩⟩
  · change ∀ x, HasDerivAt (fun t => transport (F (t+s))) (collision (F (x+s))) x
    exact shift_deriv (X := Velocity) transport collision F s he
  change density (F (0+s)) = _
  rw [zero_add,hs]

lemma period_zero {f : ℝ → ℝ} {c u : ℝ} (hc : Tendsto f atTop (𝓝 c))
    (hu : f u < c) {s : ℝ} (hs : Function.Periodic f s) : s = 0 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hc.eventually (lt_mem_nhds hu))
  have hn (a : ℝ) (hp : 0 < a) (ha : Function.Periodic f a) : False := by
    obtain ⟨n,h⟩ := exists_nat_gt ((B-u)/a)
    have h' := (div_lt_iff₀ hp).mp h
    have hx := hB (u + n*a) (by linarith)
    exact hx.ne (ha.nat_mul n u).symm
  exact le_antisymm (le_of_not_gt (fun h => hn _ h hs))
    (le_of_not_gt fun h => hn _ (neg_pos.mpr h) hs.neg)

theorem exhaustive_translates (hc : SonicLimit) :
    ∀ᶠ m in weakMach, ∃ F : BVelocity, shock m F ∧ ∀ G : BVelocity,
      Tendsto G atBot (𝓝 (upstream m).M) → Tendsto G atTop (𝓝 (rightGas m).M) →
      stationary G → (∀ x, Nonnegative (G x)) → ∃! s : ℝ, translateProfile G s = F := by
  filter_upwards [self_mem_nhdsWithin,exhaustive_weak hc sonic.liftMoments sonic.lift_apply]
    with m hm hu
  obtain ⟨F,hF,_,_,hi⟩ := hu
  refine ⟨F,hF,fun G hl hr he hp => ?_⟩
  obtain ⟨s,hs⟩ := phase_translate hm hl hr he hp
  have hs' := hi _ hs
  refine ⟨s,hs',fun t ht => ?_⟩
  have h₀ : density (G s) = (density (upstream m).M + density (rightGas m).M)/2 := by
    have h := hs.1.2.2.2
    change density (G (0+s)) = _ at h
    rwa [zero_add] at h
  have hl' : density (G s) < density (rightGas m).M := by
    rw [h₀]
    linarith [end_density_lt (m := m) hm]
  apply sub_eq_zero.mp
  apply period_zero (f := fun x => density (G x)) ((density.continuous.tendsto _).comp hr) hl'
  intro x
  have hh : G (x-s+t) = G (x-s+s) := DFunLike.congr_fun (ht.trans hs'.symm) (x-s)
  rw [sub_add_cancel,show x-s+t = x+(t-s) by ring] at hh
  exact congrArg density hh

end Shock.Fredholm
