import Shock.Fredholm.NegativeContact
import Shock.Fredholm.PathEquation
import Shock.Fredholm.Crossing

/-! Full-space slab topology, sonic limit and the ordered transport equation. -/
noncomputable section
open Filter Topology Set MeasureTheory
open HardSpheres (V axial E velocityQ)
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def profileSlab (a b : ℝ) :=
  {z : ℝ × BVelocity | z.1 ∈ Icc a b ∧ shock z.1 z.2}

def SlabCompact : Prop :=
  ∀ a b : ℝ, 1 < a → a ≤ b → IsCompact (profileSlab a b)

def SonicLimit : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ m in weakMach, ∀ F : BVelocity, shock m F → ‖F - fixed sonic.M‖ ≤ r

def SequentialSonic : Prop :=
  ∀ (m : ℕ → ℝ) (F : ℕ → BVelocity), (∀ n, 1 < m n) → Tendsto m atTop (𝓝 1) →
    (∀ n, shock (m n) (F n)) → Tendsto F atTop (𝓝 (fixed sonic.M))

theorem sonic_iff_sequential : SonicLimit ↔ SequentialSonic := by
  constructor
  · intro h m F hm ht hf
    have hu : Tendsto m atTop weakMach :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hm⟩
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hu.eventually (h _ (half_pos hr))] with n hn
    rw [dist_eq_norm]
    exact (hn _ (hf n)).trans_lt (half_lt_self hr)
  intro h r hr
  by_contra he
  have ht := (not_eventually.mp he).and_eventually
    (show ∀ᶠ m in weakMach, 1 < m from self_mem_nhdsWithin)
  obtain ⟨m,hm,hp⟩ := exists_seq_forall_of_frequently ht
  have hx (n : ℕ) : ∃ F : BVelocity, shock (m n) F ∧ r < ‖F - fixed sonic.M‖ := by
    have hh := (hp n).1
    push Not at hh
    exact hh
  choose F hf hh using hx
  have hu := h m F (fun n => (hp n).2) (hm.mono_right nhdsWithin_le_nhds) hf
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hu r hr).exists
  rw [dist_eq_norm] at hn
  exact (hh n).asymm hn

def boundedQ (F : BVelocity) : BVelocity :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => collision (F t))
    ((continuous_iff_continuousAt.mpr fun f => (collision_derivative f).continuousAt).comp F.continuous)
    (‖F‖ * (collisionConstant * ‖F‖)) (fun t => by
      have := collisionConstant_nn
      have hh := F.norm_coe_le_norm t
      exact (collision_bound (F t)).trans (mul_le_mul hh (mul_le_mul_of_nonneg_left hh this)
        (mul_nonneg this (norm_nonneg (F t))) (norm_nonneg _)))

lemma stationary_iff_integral (F : BVelocity) :
    stationary F ↔ ∀ x y : ℝ, transport (F y) - transport (F x) =
      ∫ t in x..y, boundedQ F t := by
  constructor
  · intro h x y
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h t) ((boundedQ F).continuous.intervalIntegrable _ _)).symm
  intro h x
  have he : (fun t => transport (F t)) =
      fun t => (∫ s in (0:ℝ)..t, boundedQ F s) + transport (F 0) := by
    funext t
    rw [← h]
    exact (sub_add_cancel (transport (F t)) (transport (F 0))).symm
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right ((boundedQ F).continuous.intervalIntegrable _ _)
    (boundedQ F).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (boundedQ F).continuous.continuousAt).add_const _

lemma evaluate_transport (F : BVelocity) (x y : ℝ) (v : V) :
    coord v (transport (F y) - transport (F x)) =
      load v * (axial v * (physical (F y) v - physical (F x) v)) := by
  rw [map_sub (coord v),coord_source,coord_source,transport_physical,transport_physical]
  ring

lemma evaluate_integral (F : BVelocity) (x y : ℝ) (v : V) :
    coord v (∫ t in x..y, boundedQ F t) =
      load v * ∫ t in x..y, velocityQ (physical (F t)) v := by
  rw [← (coord v).intervalIntegral_comp_comm ((boundedQ F).continuous.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  have he (t : ℝ) : coord v (boundedQ F t) = load v * velocityQ (physical (F t)) v :=
    (coord_source _ _).trans (congrArg (load v * ·) (source_collision (F t) v))
  simp_rw [he]

theorem stationary_iff_integrated (F : BVelocity) :
    stationary F ↔ ∀ (x y : ℝ) (v : V),
      axial v * (physical (F y) v - physical (F x) v) =
        ∫ t in x..y, velocityQ (physical (F t)) v := by
  rw [stationary_iff_integral]
  constructor
  · intro h x y v
    apply mul_left_cancel₀ (load_pos v).ne'
    rw [← evaluate_transport,← evaluate_integral,h x y]
  intro h x y
  apply coord_ext
  intro v
  rw [evaluate_transport,evaluate_integral,h]

lemma centered_iff {m : ℝ} (hm : 1 < m) (F : BVelocity) :
    centered m F ↔ (∫ v, physical (F 0) v) = (1 + downstreamDensity m)/2 := by
  rw [centered,density_apply,Gas.physical_density,Gas.physical_density,rightGas_eq hm.le,
    upstream,downstream,normalized_mass,normalized_mass]

theorem shock_iff {m : ℝ} (hm : 1 < m) (F : BVelocity) :
    shock m F ↔
      Tendsto F atBot (𝓝 (upstream m).M) ∧ Tendsto F atTop (𝓝 (downstream m hm.le).M) ∧
      (∀ (x y : ℝ) (v : V), axial v * (physical (F y) v - physical (F x) v) =
        ∫ t in x..y, velocityQ (physical (F t)) v) ∧
      (∫ v, physical (F 0) v) = (1 + downstreamDensity m)/2 ∧
      ∀ x v, 0 ≤ physical (F x) v := by
  rw [shock,signedShock,stationary_iff_integrated,centered_iff hm,rightGas_eq hm.le]
  simp only [and_assoc,Nonnegative]

theorem stationary_iff_ordered (F : BVelocity) :
    stationary F ↔ ∀ (x y : ℝ), x < y → ∀ v : V,
      axial v * (physical (F y) v - physical (F x) v) =
        ∫ t in x..y, velocityQ (physical (F t)) v := by
  rw [stationary_iff_integrated]
  refine ⟨fun h x y _ v => h x y v,?_⟩
  intro h x y v
  rcases lt_trichotomy x y with hl|he|hg
  · exact h x y hl v
  · subst x
    simp
  rw [intervalIntegral.integral_symm,← h y x hg v]
  ring

theorem stationary_grazing {F : BVelocity} (h : stationary F) (x : ℝ) {v : V} (hv : axial v = 0) :
    velocityQ (physical (F x)) v = 0 := by
  have hd := clm_derivative (Y := Velocity) (Z := ℝ) (coord v) (h x)
  change HasDerivAt (fun t => drift v * coord v (F t)) (coord v (collision (F x))) x at hd
  simp only [drift,hv,zero_div,zero_mul] at hd
  have hz := hd.unique (hasDerivAt_const x (0:ℝ))
  rw [coord_source,source_collision] at hz
  exact (mul_eq_zero.mp hz).resolve_left (load_pos v).ne'

end Shock.Fredholm
