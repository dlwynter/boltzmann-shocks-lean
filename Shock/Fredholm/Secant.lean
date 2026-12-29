import Shock.Fredholm.EndPaths

/-! Divided differences without parameter differentiation under the collision integral.
The equilibrium identity supplies the linear equation for each secant. -/
noncomputable section
open Set Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α : Type*} {l : Filter α} {f g : α → X} {x y : X}
omit [NormedSpace ℝ X] in
lemma lim_sub (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i - g i) l (𝓝 (x-y)) := hf.sub hg
omit [NormedSpace ℝ X] in
lemma lim_add (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x+y)) := hf.add hg
lemma lim_scale {u : α → ℝ} {c : ℝ} (hu : Tendsto u l (𝓝 c)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => u i • f i) l (𝓝 (c • x)) := hu.smul hf
lemma lim_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : α → X →L[ℝ] Y} {A : X →L[ℝ] Y} (hB : Tendsto B l (𝓝 A)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => B i (f i)) l (𝓝 (A x)) := by
  have hc : Continuous fun p : (X →L[ℝ] Y) × X => p.1 p.2 := by fun_prop
  exact (hc.tendsto (A,x)).comp (hB.prodMk_nhds hf)
lemma lim_secant {B : X →L[ℝ] Endomorphism X} (hf : Tendsto f l (𝓝 x)) (A : Endomorphism X) :
    Tendsto (fun i => A - (1/2:ℝ) • B (f i - x)) l (𝓝 A) := by
  have ht := hf.sub_const x
  rw [sub_self] at ht
  have hd := ((B.continuous.tendsto 0).comp ht).const_smul (1/2:ℝ)
  rw [map_zero,smul_zero] at hd
  simpa only [sub_zero] using! (tendsto_const_nhds (x := A)).sub hd

theorem solve_limit {ι : Type*} {l : Filter ι} {A : Endomorphism X}
    (hi : A.IsInvertible) {B : ι → Endomorphism X} (hB : Tendsto B l (𝓝 A))
    {x : ι → X} {z : X} (hx : Tendsto (fun i => B i (x i)) l (𝓝 z)) :
    Tendsto x l (𝓝 (A.inverse z)) := by
  let y := A.inverse z
  have hh : A y = z := hi.self_apply_inverse z
  have ht : Tendsto (fun i => B i y) l (𝓝 z) := by
    rw [← hh]
    exact ((ContinuousLinearMap.apply ℝ X y).continuous.tendsto A).comp hB
  have hr := (hx.sub ht).norm
  rw [sub_self,norm_zero] at hr
  let C := ‖A.inverse‖
  have hm := (tendsto_iff_norm_sub_tendsto_zero.mp hB).const_mul C
  rw [mul_zero] at hm
  have hd := hr.const_mul (2*C)
  rw [mul_zero] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi'
  have h₁ : ‖x i - y‖ ≤ C * ‖A (x i-y)‖ := by
    have h := A.inverse.le_opNorm (A (x i-y))
    rwa [hi.inverse_apply_self] at h
  have he : A (x i-y) = B i (x i) - B i y - (B i-A) (x i-y) := by
    rw [sub_apply,← map_sub (B i),sub_sub_cancel]
  have h₂ := (norm_sub_le (B i (x i)-B i y) ((B i-A) (x i-y))).trans
    (add_le_add_right ((B i-A).le_opNorm _) _)
  rw [he] at h₁
  have hl := h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg A.inverse))
  change C * ‖B i-A‖ < 1/2 at hi'
  change ‖x i - y‖ ≤ 2*C * ‖B i (x i) - B i y‖
  linarith only [hl,mul_le_mul_of_nonneg_right hi'.le (norm_nonneg (x i-y))]

lemma opposite_secant (B : X →L[ℝ] Endomorphism X) (hs : ∀ x y, B x y = B y x)
    {f g : X} (hf : B f f = 0) (hg : B g g = 0) :
    B f (g-f) = -B g (g-f) := by
  rw [map_sub,map_sub,hf,hg,sub_zero,zero_sub,neg_neg,hs]

lemma secant_zero (B : X →L[ℝ] Endomorphism X) (hs : ∀ x y, B x y = B y x)
    {f g : X} (hf : B f f = 0) (hg : B g g = 0) (t : ℝ) :
    B f (t • (g-f)) + (1/2:ℝ) • B (g-f) (t • (g-f)) = 0 := by
  have ho := opposite_secant B hs hf hg
  rw [map_smul,map_smul (B (g-f)),map_sub B,sub_apply,ho]
  module

end

theorem Gas.L_self (m : Gas) : L m.M m.M = 0 := m.L_tangent (1,0,0,0,0)

theorem Gas.opposite (m n : Gas) : L m.M (n.M-m.M) = -L n.M (n.M-m.M) :=
  opposite_secant (X := Velocity) L L_symm m.L_self n.L_self

def scaled (g : ℝ → Gas) (t : ℝ) : Velocity := (t-1)⁻¹ • ((g t).M-sonic.M)
def secantOp (g : ℝ → Gas) (t : ℝ) : VelocityOp :=
  sonic.gauge - (1/2:ℝ) • L ((g t).M-sonic.M)

def slopeVector (p : Moments) := sonic.micro (sonic.liftMoments p)

lemma scaled_eq (g : ℝ → Gas) {t : ℝ} (ht : 1 < t) :
    (t-1) • scaled g t = (g t).M-sonic.M :=
  smul_inv_smul₀ (sub_pos.mpr ht).ne' _

lemma scaled_equation (g : ℝ → Gas) {t : ℝ} (ht : 1 < t) {p : Moments}
    (hp : momentsY (g t).M - momentsY sonic.M = (t-1) • p) :
    secantOp g t (scaled g t) = sonic.liftMoments p := by
  have hm : momentsY (scaled g t) = p := by
    rw [scaled,map_smul momentsY,map_sub momentsY,hp,inv_smul_smul₀ (sub_pos.mpr ht).ne']
  have hz := secant_zero (X := Velocity) L L_symm sonic.L_self (g t).L_self (t-1)⁻¹
  change sonic.gauge (scaled g t) - (1/2:ℝ) • L ((g t).M-sonic.M) (scaled g t) = _
  rw [Gas.gauge_apply,hm]
  exact (sub_sub (sonic.liftMoments p) _ _).trans
    ((congrArg (fun u => sonic.liftMoments p - u) hz).trans (velocity_sub_zero _))

theorem scaled_limit (g : ℝ → Gas) (p : ℝ → Moments)
    (hg : Tendsto (fun t => (g t).M) (𝓝 1) (𝓝 sonic.M))
    (hc : Continuous p) (hp : ∀ t, 1 < t → momentsY (g t).M - momentsY sonic.M = (t-1) • p t) :
    Tendsto (scaled g) (𝓝[>] 1) (𝓝 (slopeVector (p 1))) := by
  have he := lim_secant (X := Velocity) (B := L) hg sonic.gauge
  have hs := (sonic.liftMoments.continuous.comp hc).tendsto 1
  have hb : Tendsto (secantOp g) (𝓝[>] 1) (𝓝 sonic.gauge) := he.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun t => secantOp g t (scaled g t)) (𝓝[>] 1) (𝓝 (sonic.liftMoments (p 1))) := by
    refine (hs.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (scaled_equation g ht' (hp t ht')).symm
  exact solve_limit (X := Velocity) sonic.gauge_inv hb hz

theorem scaled_left :
    Tendsto (scaled upstream) (𝓝[>] 1) (𝓝 (slopeVector (leftSlope 1))) :=
  scaled_limit _ leftSlope (left_cont.tendsto 1) leftSlope_cont (fun t _ => left_moments t)

theorem scaled_right :
    Tendsto (scaled rightGas) (𝓝[>] 1) (𝓝 (slopeVector (rightSlope 1))) :=
  scaled_limit _ rightSlope (by simpa only [right_one] using right_cont.tendsto 1)
    rightSlope_cont right_moments

end Shock.Fredholm
