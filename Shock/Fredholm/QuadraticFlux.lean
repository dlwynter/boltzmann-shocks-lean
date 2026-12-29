import Shock.Fredholm.CollisionForm

/-! Bounds on the polarized flux and its derivatives along an entire solution.
All estimates take place after the Gaussian bootstrap. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology
open OAI.BoltzmannNonuniqueness (sphereArea)
namespace Shock.Fredholm.Gas
set_option backward.isDefEq.respectTransparency false
variable (m : Gas)

def fluxDensity (f k : Velocity) (v : V) := axial v * physical f v * m.ratio k v
def Qflux (f k : Velocity) := ∫ v, m.fluxDensity f k v

lemma fluxDensity_cont (f k : Velocity) : Continuous (m.fluxDensity f k) := by
  unfold fluxDensity axial
  fun_prop

lemma probe_cont (f k : Velocity) : Continuous (m.probe f k) :=
  (source_cont _).mul (m.ratio_cont _)

def transportBound (B C : ℝ) (v : V) := m.A * B * C * m.row v
def probeBound (C B : ℝ) (v : V) :=
  ∫ p : V × S, 4*C*B * (m.A^2 * (m.row v * m.row p.1)) ∂pairVol

lemma transportBound_integrable (B C : ℝ) : Integrable (m.transportBound B C) :=
  m.row_integrable.const_mul _

lemma probeBound_integrable (C B : ℝ) : Integrable (m.probeBound C B) := by
  have hm := (measurePreserving_prodAssoc (volume : Measure V) (volume : Measure V) sphereArea).symm
  exact (hm.integrable_comp_of_integrable
    ((((m.row_integrable.mul_prod m.row_integrable).const_mul (m.A^2)).comp_fst sphereArea).const_mul
      (4*C*B))).integral_prod_left

variable {m} {C B : ℝ} {f k : Velocity}

lemma Controlled.flux_bound (h : m.Controlled C f) (g : m.Controlled B k) (v : V) :
    ‖m.fluxDensity f k v‖ ≤ m.transportBound C B v := by
  have he : m.fluxDensity f k v =
      m.A * (m.q v * m.ratio f v) * (m.q v * m.ratio k v) * (axial v * m.q v^2) := by
    rw [fluxDensity,← ratio_apply,μ_q]
    ring
  rw [he,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul (axial v),
    abs_of_pos m.pos,abs_of_nonneg (sq_nonneg (m.q v))]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h v) m.pos.le) (g v)
    (abs_nonneg _) (mul_nonneg m.pos.le h.nn))
    (mul_le_mul_of_nonneg_right ((abs_axial_le_norm _).trans (by linarith : ‖v‖ ≤ 1+‖v‖))
      (sq_nonneg _)) (by positivity) (mul_nonneg (mul_nonneg m.pos.le h.nn) g.nn)

lemma Controlled.flux_integrable (h : m.Controlled C f) (g : m.Controlled B k) :
    Integrable (m.fluxDensity f k) :=
  (m.transportBound_integrable _ _).mono' (m.fluxDensity_cont _ _).aestronglyMeasurable
    (Eventually.of_forall (h.flux_bound g))

lemma Controlled.probe_bound (h : m.Controlled C f) (g : m.Controlled B k) (v : V) :
    ‖m.probe f k v‖ ≤ m.probeBound C B v := by
  rw [probe_integral]
  exact norm_integral_le_of_norm_le
    ((((m.row_integrable.const_mul (m.row v)).const_mul (m.A^2)).const_mul (4*C*B)).comp_fst
      sphereArea) (Eventually.of_forall fun p => h.cross_bound g ((v,p.1),p.2))

lemma scalar_chain {u v : ℝ → ℝ} {a b P Q t : ℝ}
    (hu : HasDerivAt (fun s => a * u s) P t)
    (hv : HasDerivAt (fun s => a * v s) Q t) :
    HasDerivAt (fun s => a * u s * (v s / b)) (P * (v t/b) + Q * (u t/b)) t := by
  by_cases ha : a = 0
  · have hp := hu.unique (show HasDerivAt (fun s => a * u s) 0 t by
      simpa [ha] using (hasDerivAt_const (x := t) (0:ℝ)))
    have hq := hv.unique (show HasDerivAt (fun s => a * v s) 0 t by
      simpa [ha] using (hasDerivAt_const (x := t) (0:ℝ)))
    simpa [ha,hp,hq] using (hasDerivAt_const (x := t) (0:ℝ))
  have he : HasDerivAt v (Q / a) t := by
    simpa [ha] using! hv.div_const a
  convert hu.mul (he.div_const b) using 1
  by_cases hb : b = 0
  · simp [hb]
  field_simp

def Solution (m : Gas) (h : BVelocity) :=
  ∀ t, HasDerivAt (fun s => transport (h s)) (L m.M (h t)) t

lemma Solution.scalar {h : BVelocity} (he : m.Solution h) (t : ℝ) (v : V) :
    HasDerivAt (fun s => axial v * physical (h s) v) (source (L m.M (h t)) v) t := by
  have hd := clm_derivative (Y := Velocity) (Z := ℝ) (coord v) (he t)
  simp_rw [← transport_physical]
  exact hd.div_const (load v)

lemma Solution.control {h : BVelocity} (he : m.Solution h) :
    ∃ C, ∀ x, m.Controlled C (h x) := by
  obtain ⟨B,hB,hg⟩ := maxwellian_entire_gaussian m.pos m.rate_pos m.center h
    (fun t v => by
      have h₁ := he.scalar t v
      rw [source_L,funext m.M_apply] at h₁
      exact h₁)
  exact ⟨B/m.A,fun t => m.controlled_of_warm (h t) (hg t)⟩

lemma Solution.affine {h : BVelocity} (he : m.Solution h) (x a t : ℝ) (v : V) :
    HasDerivAt (fun r => axial v * physical (h (x+a*r)) v)
      (a * source (L m.M (h (x+a*t))) v) t := by
  have hi := (he.scalar (x+a*t) v).comp t (((hasDerivAt_id' t).const_mul a).const_add x)
  simpa [mul_comm _ a,Function.comp_def] using! hi

lemma Solution.density_chain {h : BVelocity} (he : m.Solution h) (x y a b t : ℝ) (v : V) :
    HasDerivAt (fun r => m.fluxDensity (h (x+a*r)) (h (y+b*r)) v)
      (a * m.probe (h (x+a*t)) (h (y+b*t)) v + b * m.probe (h (y+b*t)) (h (x+a*t)) v) t := by
  unfold probe
  rw [← mul_assoc,← mul_assoc b]
  exact scalar_chain (a := axial v) (b := m.μ v) (u := fun r => physical (h (x+a*r)) v)
    (v := fun r => physical (h (y+b*r)) v) (he.affine x a t v) (he.affine y b t v)

theorem Solution.flux_derivative {h : BVelocity} (he : m.Solution h) (x y a b t : ℝ) :
    HasDerivAt (fun r => m.Qflux (h (x+a*r)) (h (y+b*r)))
      (-(a+b) * m.D (h (x+a*t)) (h (y+b*t))) t := by
  obtain ⟨N,hN⟩ := he.control
  let u := fun r => h (x+a*r)
  let v := fun r => h (y+b*r)
  let F := fun r => m.fluxDensity (u r) (v r)
  let G := fun r z => a * m.probe (u r) (v r) z + b * m.probe (v r) (u r) z
  have hu (r) : m.Controlled N (u r) := hN _
  have hv (r) : m.Controlled N (v r) := hN _
  have hi := (m.probeBound_integrable N N).const_mul (|a|+|b|)
  have hd : HasDerivAt (fun r => ∫ z, F r z) (∫ z, G t z) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (x₀ := t) univ_mem (Eventually.of_forall (fun r =>
        (m.fluxDensity_cont (u r) (v r)).aestronglyMeasurable))
      ((hu t).flux_integrable (hv t)) ?_ ?_ hi ?_).2
    · exact (((m.probe_cont _ _).const_mul a).add
        ((m.probe_cont _ _).const_mul b)).aestronglyMeasurable
    · refine Eventually.of_forall fun z r _ => ?_
      change ‖a * m.probe (u r) (v r) z + b * m.probe (v r) (u r) z‖ ≤
        (|a|+|b|) * m.probeBound N N z
      rw [add_mul]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Real.norm_eq_abs a,Real.norm_eq_abs b]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hu r).probe_bound (hv r) z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ((hv r).probe_bound (hu r) z) (abs_nonneg _))
    exact Eventually.of_forall fun z r _ => he.density_chain x y a b r z
  have hh : (∫ z, G t z) = -(a+b)*m.D (u t) (v t) := by
    unfold G
    rw [integral_add (((hu t).probe_integrable (hv t)).const_mul a)
      (((hv t).probe_integrable (hu t)).const_mul b),integral_const_mul,integral_const_mul]
    have hs := (hu t).symmetric (hv t)
    unfold D at *
    rw [neg_inj.mp hs]
    ring
  rw [hh] at hd
  exact hd

theorem Solution.zero_dissipation {h : BVelocity} (he : m.Solution h) (x : ℝ) :
    m.D (h x) (h x) = 0 := by
  obtain ⟨N,hN⟩ := he.control
  refine reflection_rigidity (fun s t => m.Qflux (h s) (h t))
    (fun s t => m.D (h s) (h t)) (B := ∫ v, m.transportBound N N v)
    (fun t => ?_) (fun t => (hN t).nonneg) (fun s t => (hN s).polar (hN t))
    he.flux_derivative x
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (m.transportBound_integrable N N)
    (Eventually.of_forall ((hN t).flux_bound (hN t)))

end Shock.Fredholm.Gas
