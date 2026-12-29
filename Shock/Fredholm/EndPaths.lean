import Shock.Fredholm.GasContinuity

/-! Continuity in Mach number, and exact first divided differences of the physical moments. -/
noncomputable section
open Set Filter Topology
open scoped Real
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def rightGas (m : ℝ) := downstream (max 1 m) (le_max_left _ _)
lemma rightGas_eq {m : ℝ} (hm : 1 ≤ m) : rightGas m = downstream m hm := by
  unfold rightGas
  simp only [max_eq_right hm]

lemma right_one : rightGas 1 = sonic := by
  rw [rightGas_eq le_rfl]
  have h₁ : downstreamDensity 1 = 1 := by norm_num [downstreamDensity]
  have h₂ : downstreamSpeed sonicSpeed 1 = sonicSpeed*1 := by unfold downstreamSpeed; ring
  have h₃ : downstreamTemp 1 = 1 := by norm_num [downstreamTemp]
  unfold downstream sonic upstream
  simp only [h₁,h₂,h₃]

lemma continuous_normalized {ι : Type*} [TopologicalSpace ι] (ρ u T : ι → ℝ)
    (hρ : ∀ x, 0 < ρ x) (hT : ∀ x, 0 < T x)
    (cρ : Continuous ρ) (cu : Continuous u) (cT : Continuous T) :
    Continuous fun x => (normalizedGas (ρ x) (u x) (T x) (hρ x) (hT x)).M := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let g := fun t => normalizedGas (ρ t) (u t) (T t) (hρ t) (hT t)
  apply (g x).M_limit (g := g)
  · apply Continuous.tendsto
    change Continuous fun t => ρ t / (2 * π * T t) ^ ((3:ℝ)/2)
    have ht : Continuous (fun t => (2 * π * T t) ^ ((3:ℝ)/2)) :=
      (continuous_const.mul cT).rpow_const (fun t => Or.inr (by norm_num))
    exact cρ.div ht (fun t => by have := hT t; positivity)
  · exact (continuous_const.mul cT).inv₀ (fun t => mul_ne_zero (by norm_num) (hT t).ne') |>.tendsto x
  exact cu.tendsto x

@[fun_prop] lemma left_cont : Continuous (fun m => (upstream m).M) :=
  continuous_normalized (fun _ => 1) (fun m => sonicSpeed*m) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) continuous_const (by fun_prop) continuous_const

@[fun_prop] lemma right_cont : Continuous (fun m => (rightGas m).M) := by
  apply continuous_normalized (fun m => downstreamDensity (max 1 m))
    (fun m => downstreamSpeed sonicSpeed (max 1 m)) (fun m => downstreamTemp (max 1 m))
    (fun _ => downstreamDensity_pos _ (le_max_left _ _))
    (fun _ => downstreamTemp_pos _ (le_max_left _ _))
  · unfold downstreamDensity
    fun_prop (disch := intros; positivity)
  · unfold downstreamSpeed
    fun_prop (disch := intros; positivity)
  unfold downstreamTemp
  fun_prop (disch := intros; positivity)

lemma left_wave_limit : Tendsto (fun m => (upstream m).wave sonicSpeed) (𝓝 1) (𝓝 rStar) := by
  rw [← sonic_wave]
  let q := fun m : ℝ => (upstream m).coeff (0,-sonicSpeed,1/3,0,0)
  have he (m : ℝ) : (upstream m).wave sonicSpeed = (upstream m).tangent (q m) := by
    rw [Gas.wave]
    have h₁ : (upstream m).mass = 1 := normalized_mass zero_lt_one zero_lt_one
    have h₂ : (upstream m).T = 1 := normalized_T zero_lt_one zero_lt_one
    rw [h₁,h₂]
    simp only [mul_one,div_one]
    rfl
  unfold sonic
  simp only [he]
  exact (upstream 1).tangent_limit (g := upstream) (p := q 1)
    tendsto_const_nhds tendsto_const_nhds
    ((show Continuous (fun m => (upstream m).u) by unfold upstream normalizedGas; fun_prop).tendsto 1)
    ((show Continuous q by unfold q Gas.coeff upstream normalizedGas; fun_prop).tendsto 1)

def leftSlope (m : ℝ) : Moments := (0,sonicSpeed,(5/3)*(m+1),0,0)
def rightSlope (m : ℝ) : Moments := (3*(m+1)/(m^2+3),sonicSpeed,(25/6)*(m+1),0,0)

@[fun_prop] lemma leftSlope_cont : Continuous leftSlope := by unfold leftSlope; fun_prop
@[fun_prop] lemma rightSlope_cont : Continuous rightSlope := by
  unfold rightSlope; fun_prop (disch := intros; positivity)

theorem left_moments (m : ℝ) :
    momentsY (upstream m).M - momentsY sonic.M = (m-1) • leftSlope m := by
  rw [Gas.physical_moments,Gas.physical_moments,sonic_mass,sonic_T,sonic_u]
  unfold upstream
  simp only [normalized_T,normalized_mass,Prod.smul_mk,
    smul_eq_mul,Prod.mk.injEq,Prod.mk_sub_mk,leftSlope]
  change _ ∧ sonicSpeed*m * 1 - sonicSpeed*1 = _ ∧
    ((sonicSpeed*m)^2+3*1)*1-(sonicSpeed^2+3*1)*1 = _ ∧ _ ∧ _
  rw [mul_pow,speed_squared]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem right_moments (m : ℝ) (hm : 1 < m) :
    momentsY (rightGas m).M - momentsY sonic.M = (m-1) • rightSlope m := by
  rw [rightGas_eq hm.le,Gas.physical_moments,Gas.physical_moments,sonic_mass,sonic_T,sonic_u]
  unfold downstream
  simp only [normalized_T,normalized_mass,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq,
    Prod.mk_sub_mk,rightSlope]
  change _ ∧ downstreamSpeed sonicSpeed m * downstreamDensity m - sonicSpeed*1 = _ ∧
    ((downstreamSpeed sonicSpeed m)^2+3*downstreamTemp m)*downstreamDensity m -
      (sonicSpeed^2+3*1)*1 = _ ∧ _ ∧ _
  have hm0 : 0 < m := by linarith
  unfold downstreamDensity downstreamSpeed downstreamTemp
  simp only [div_pow,mul_pow,speed_squared]
  refine ⟨?_,?_,?_,by ring,by ring⟩ <;> field_simp <;> ring

theorem chord_moments : rightSlope 1 - leftSlope 1 = (3/2:ℝ) • momentsY rStar := by
  rw [← sonic_wave,Gas.wave_moments,sonic_T,sonic_u,speed_squared]
  norm_num [rightSlope,leftSlope,Prod.mk_sub_mk,Prod.smul_mk]
  refine ⟨?_,rfl⟩
  nlinarith [speed_squared]

end Shock.Fredholm
