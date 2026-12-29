import Shock.Fredholm.Secant

/-! The projected crossing, including the exact opposite signs on the chord. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

abbrev weakMach := 𝓝[>] (1:ℝ)
def chord (t : ℝ) := (rightGas t).M - (upstream t).M
def direction (t : ℝ) := scaled rightGas t - scaled upstream t
def leftVector := slopeVector (leftSlope 1)
def rightVector := slopeVector (rightSlope 1)

lemma slope_rStar : slopeVector (momentsY rStar) = rStar := by
  have hr : L sonic.M rStar = 0 := sonic.L_tangent zStar
  have hg : sonic.gauge rStar = sonic.liftMoments (momentsY rStar) := by
    rw [Gas.gauge_apply,hr,velocity_sub_zero]
  unfold slopeVector
  rw [← hg]
  exact sonic.gauge_inv.inverse_apply_self _

lemma slope_chord : rightVector - leftVector = (3/2:ℝ) • rStar := by
  unfold rightVector leftVector slopeVector
  rw [← map_sub sonic.micro,← map_sub sonic.liftMoments,chord_moments,
    map_smul sonic.liftMoments,map_smul sonic.micro]
  exact congrArg ((3/2:ℝ) • ·) slope_rStar

theorem direction_limit : Tendsto direction weakMach (𝓝 ((3/2:ℝ) • rStar)) := by
  rw [← slope_chord]
  exact lim_sub (X := Velocity) scaled_right scaled_left

theorem direction_eq (t : ℝ) : direction t = (t-1)⁻¹ • chord t := by
  unfold direction scaled chord
  rw [← smul_sub (t-1)⁻¹ ((rightGas t).M - sonic.M) ((upstream t).M - sonic.M)]
  exact congrArg ((t-1)⁻¹ • ·)
    (sub_sub_sub_cancel_right (rightGas t).M (upstream t).M sonic.M)

lemma chord_eq {t : ℝ} (ht : 1 < t) : (t-1) • direction t = chord t := by
  rw [direction_eq]
  exact smul_inv_smul₀ (sub_pos.mpr ht).ne' _

lemma chord_flux {t : ℝ} (ht : 1 < t) : flux (chord t) = 0 := by
  rw [chord,rightGas_eq ht.le,map_sub flux,end_flux_eq t ht,sub_self]

lemma direction_flux {t : ℝ} (ht : 1 < t) : flux (direction t) = 0 := by
  rw [direction_eq,map_smul flux,chord_flux ht,smul_zero]

def projected (b : Lifting) (u v : Velocity) := acoustic b (L u v)

theorem projected_limit (b : Lifting) {x y : ℝ → Velocity} {f g : Velocity}
    (hx : Tendsto x weakMach (𝓝 f)) (hy : Tendsto y weakMach (𝓝 g)) :
    Tendsto (fun t => projected b (x t) (y t)) weakMach (𝓝 (projected b f g)) := by
  have ht := lim_apply (X := Velocity) (Y := Velocity) ((L.continuous.tendsto f).comp hx) hy
  exact ((acoustic b).continuous.tendsto _).comp ht

lemma projected_smul (b : Lifting) (c : ℝ) (f g : Velocity) :
    projected b f (c • g) = c * projected b f g := by
  rw [projected,projected,map_smul (L f),map_smul (acoustic b),smul_eq_mul]

lemma projected_scale (b : Lifting) (c : ℝ) (f g : Velocity) :
    projected b (c • f) g = c * projected b f g := by
  rw [projected,projected,L_symm (c • f),L_symm f,map_smul (L g),map_smul (acoustic b),smul_eq_mul]

lemma projected_sub (b : Lifting) (f g h : Velocity) :
    projected b (f-g) h = projected b f h - projected b g h := by
  rw [projected,projected,projected,L_symm (f-g),L_symm f,L_symm g,map_sub (L h),map_sub (acoustic b)]

theorem crossing_left (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    projected b leftVector rStar = sonicSpeed * sigmaStar := by
  have hu : Tendsto (fun m => (upstream m).wave sonicSpeed) weakMach (𝓝 rStar) :=
    left_wave_limit.mono_left nhdsWithin_le_nhds
  have hw := projected_limit b scaled_left hu
  have hs := ((pairWith zStar).continuous.comp momentsY.continuous).tendsto rStar
  have hd := ((hs.comp hu).div_const DStar).const_mul sonicSpeed
  change Tendsto _ weakMach (𝓝 (sonicSpeed * (pairing zStar (momentsY rStar) / DStar))) at hd
  rw [sonic_pair_value] at hd
  refine tendsto_nhds_unique_of_eventuallyEq hw hd ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 1 < t := ht
  have hT : (upstream t).T = 1 := normalized_T zero_lt_one zero_lt_one
  have he := acoustic_crossing b hb (upstream t) sonicSpeed (by rw [hT,speed_squared]; norm_num)
  dsimp only [Function.comp_apply]
  rw [scaled,projected_scale]
  change (t-1)⁻¹ * acoustic b (L ((upstream t).M - sonic.M) ((upstream t).wave sonicSpeed)) =
    sonicSpeed * (pairing zStar (momentsY ((upstream t).wave sonicSpeed)) / DStar)
  rw [map_sub L,he,show (upstream t).u = sonicSpeed*t from rfl]
  have hne := (sub_pos.mpr ht').ne'
  rw [show sonicSpeed*t-sonicSpeed = (t-1)*sonicSpeed by ring, mul_assoc,
    inv_mul_cancel_left₀ hne]

theorem opposite_projected (b : Lifting) (hb : ∀ q, moments (b q) = q) {t : ℝ} (ht : 1 < t) :
    projected b (scaled rightGas t) (direction t) = -projected b (scaled upstream t) (direction t) := by
  have he : projected b (upstream t).M (chord t) = -projected b (rightGas t).M (chord t) := by
    unfold projected chord
    rw [Gas.opposite,map_neg (acoustic b)]
  have hz : projected b sonic.M (chord t) = 0 := by
    rw [projected,acoustic_L b hb,chord_flux ht,pairing_zero,neg_zero,zero_div]
  rw [direction_eq,scaled,scaled,projected_scale,projected_scale,
    projected_smul,projected_smul,projected_sub,projected_sub,hz,he]
  ring

theorem crossing_right (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    projected b rightVector rStar = -(sonicSpeed * sigmaStar) := by
  have he := tendsto_nhds_unique_of_eventuallyEq
    (projected_limit b scaled_right direction_limit) (projected_limit b scaled_left direction_limit).neg
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact opposite_projected b hb ht)
  rw [projected_smul,projected_smul] at he
  unfold rightVector
  linarith only [he,show projected b (slopeVector (leftSlope 1)) rStar = _ from crossing_left b hb]

def rateFactor (b : Lifting) (t : ℝ) :=
  projected b (scaled upstream t) (direction t) / amplitude b (direction t)
def slowRate (b : Lifting) (t : ℝ) := (t-1) * rateFactor b t

lemma amplitude_limit (b : Lifting) :
    Tendsto (fun t => amplitude b (direction t)) weakMach (𝓝 (3/2)) := by
  have he := ((amplitude b).continuous.tendsto _).comp direction_limit
  rw [map_smul (amplitude b),amplitude_unit,smul_eq_mul,mul_one] at he
  exact he

theorem rateFactor_limit (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    Tendsto (rateFactor b) weakMach (𝓝 (sonicSpeed * sigmaStar)) := by
  have he := (projected_limit b scaled_left direction_limit).div (amplitude_limit b) (by norm_num)
  have hh : projected b (slopeVector (leftSlope 1)) rStar = _ := crossing_left b hb
  rw [projected_smul,hh,mul_div_cancel_left₀ _ (by norm_num : (3/2:ℝ) ≠ 0)] at he
  exact he

theorem crossing_positive (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∀ᶠ t in weakMach, 0 < amplitude b (chord t) ∧ 0 < slowRate b t := by
  filter_upwards [self_mem_nhdsWithin,(amplitude_limit b).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 3/2)),(rateFactor_limit b hb).eventually
    (lt_mem_nhds (mul_pos sonicSpeed_pos sigmaStar_pos))] with t ht ha hr
  have ht' : 1 < t := ht
  rw [← chord_eq ht',map_smul (amplitude b),smul_eq_mul]
  exact ⟨mul_pos (sub_pos.mpr ht') ha,mul_pos (sub_pos.mpr ht') hr⟩

end Shock.Fredholm
