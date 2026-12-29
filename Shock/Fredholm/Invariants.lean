import HardSpheres.Directions

/-! Classification of continuous collision invariants. Orthogonal additivity
reduces the equation to one quadratic on each coordinate axis, with a common
quadratic coefficient. The final two components are transverse momenta. -/
noncomputable section
open HardSpheres
open OAI.BoltzmannNonuniqueness (normalComponent scatterLeft scatterRight)
open scoped RealInnerProductSpace
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

abbrev Moments := ℝ × ℝ × ℝ × ℝ × ℝ

def normal := axis8 (Fin.last 2)
lemma inner_normal (v : V) : ⟪normal,v⟫ = axial v := axis8_inner _ _
lemma norm_normal : ‖normal‖ = 1 := axis8_norm _
lemma axial_normal : axial normal = 1 := by
  rw [← inner_normal,real_inner_self_eq_norm_sq,norm_normal,one_pow]

def polynomial (p : Moments) (v : V) :=
  p.1 + p.2.1 * axial v + p.2.2.1 * ‖v‖^2 + p.2.2.2.1 * v 0 + p.2.2.2.2 * v 1

def Invariant (g : V → ℝ) : Prop := ∀ v w (n : S),
  g (scatterLeft v w n) + g (scatterRight v w n) = g v + g w

lemma redistribute (x y z : V) (he : ‖y‖ = ‖z‖) (hy : y ≠ z) :
    ∃ n : S, normalComponent (x+y) (x-y) n ≠ 0 ∧
      scatterLeft (x+y) (x-y) n = x+z ∧ scatterRight (x+y) (x-y) n = x-z := by
  have hn := sub_ne_zero.mpr hy
  let n := direction8 (y-z) hn
  have hi : ⟪(x+y)-(x-y),y-z⟫ = ‖y-z‖^2 := by
    rw [show x+y-(x-y) = y+y by abel,inner_add_left,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,he]
    ring
  have hw : normalComponent (x+y) (x-y) n • (n:V) = y-z := by
    change ⟪(x+y)-(x-y),‖y-z‖⁻¹ • (y-z)⟫ • (‖y-z‖⁻¹ • (y-z)) = _
    rw [real_inner_smul_right,hi,smul_smul,show ‖y-z‖⁻¹ * ‖y-z‖^2 * ‖y-z‖⁻¹ = 1 by
      have := norm_pos_iff.mpr hn
      field_simp,one_smul]
  refine ⟨n,fun h => hn ?_,?_,?_⟩
  · rw [← hw,h,zero_smul]
  · rw [scatterLeft,hw]; abel
  rw [scatterRight,hw]; abel

theorem Invariant.centered {g : V → ℝ} (h : Invariant g) (x y z : V) (he : ‖y‖ = ‖z‖) :
    g (x+y) + g (x-y) = g (x+z) + g (x-z) := by
  by_cases hy : y = z
  · rw [hy]
  obtain ⟨n,_,hl,hr⟩ := redistribute x y z he hy
  simpa only [hl,hr] using (h (x+y) (x-y) n).symm

lemma jensen_linear (f : ℝ → ℝ) (hc : Continuous f) (h0 : f 0 = 0)
    (he : ∀ s t, f (s+t) + f (s-t) = 2*f s) (x : ℝ) : f x = x*f 1 := by
  have ha (s t : ℝ) : f (s+t) = f s + f t := by
    have h := he ((s+t)/2) ((s-t)/2)
    rw [show (s+t)/2 + (s-t)/2 = s by ring,show (s+t)/2 - (s-t)/2 = t by ring] at h
    have k := he ((s+t)/2) ((s+t)/2)
    rw [show (s+t)/2+(s+t)/2 = s+t by ring,sub_self,h0] at k
    linarith only [h,k]
  let F : ℝ →+ ℝ := ⟨⟨f,h0⟩,ha⟩
  have hi : f (x*1) = x * f 1 := map_real_smul F hc x 1
  rwa [mul_one] at hi

lemma quadratic_scalar (f : ℝ → ℝ) (hc : Continuous f) (h0 : f 0 = 0)
    (he : ∀ s t, f (s+t) + f (s-t) = 2*f s + 2*f t) (x : ℝ) :
    f x = f 1*x^2 := by
  have hv (s : ℝ) : f (-s) = f s := by
    have h := he 0 s
    rw [zero_add,zero_sub,h0] at h
    linarith only [h]
  let d := fun t s => f (s+t) - f (s-t)
  have hs (s t : ℝ) : d t s = d s t := by
    unfold d
    rw [add_comm s t,← neg_sub t s,hv]
  have hd (t s : ℝ) : d t s = s*d t 1 := by
    apply jensen_linear (d t) (by unfold d; fun_prop) (by simp [d,hv])
    intro a b
    have h₁ := he (a+t) b
    have h₂ := he (a-t) b
    rw [show a+t+b = a+b+t by ring, show a+t-b = a-b+t by ring] at h₁
    rw [show a-t+b = a+b-t by ring, show a-t-b = a-b-t by ring] at h₂
    unfold d
    linarith only [h₁,h₂]
  have hq (s : ℝ) : d s s = 4*f s := by
    unfold d
    have h := he s s
    rw [sub_self,h0] at h
    rw [sub_self,h0]
    linarith only [h]
  have h := hd x x
  rw [hs 1 x,hd 1 x,hq,hq] at h
  linarith only [h]

lemma axis_polynomial (f : ℝ → ℝ) (hc : Continuous f)
    (he : ∀ s t, f (s+t) + f (s-t) = 2*f s + f t + f (-t) - 2*f 0) :
    ∃ b c : ℝ, ∀ x, f x = f 0 + b*x + c*x^2 := by
  let e := fun x => (f x + f (-x))/2 - f 0
  let o := fun x => f x - f 0 - e x
  have he0 : e 0 = 0 := by simp only [e,neg_zero]; ring
  have hq (s t : ℝ) : e (s+t) + e (s-t) = 2*e s + 2*e t := by
    have h := he (-s) t
    rw [show -s+t = -(s-t) by ring,show -s-t = -(s+t) by ring] at h
    unfold e
    linarith only [he s t,h]
  have ho (s t : ℝ) : o (s+t) + o (s-t) = 2*o s := by
    unfold o
    have h : 2*e t = f t + f (-t) - 2*f 0 := by unfold e; ring
    linarith only [he s t,hq s t,h]
  have hce : Continuous e := by unfold e; fun_prop
  refine ⟨o 1,e 1,fun x => ?_⟩
  have h₁ := jensen_linear o (by unfold o; fun_prop) (by simp [o,he0]) ho x
  have h₂ := quadratic_scalar e hce he0 hq x
  change f x - f 0 - e x = x * o 1 at h₁
  linarith only [h₁,h₂]

lemma axial_shift (s : ℝ) (v : V) : axial (s • normal + v) = s + axial v := by
  rw [← inner_normal,inner_add_right,real_inner_smul_right,inner_normal,
    axial_normal,inner_normal,mul_one]

lemma axial_norm (s : ℝ) (v : V) : ‖s • normal + v‖^2 = s^2 + 2*s*axial v + ‖v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,inner_normal,norm_smul,norm_normal,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring


lemma Invariant.orthogonal {g : V → ℝ} (hi : Invariant g) (x y : V) (h : ⟪x,y⟫ = 0) :
    g (x+y) + g 0 = g x + g y := by
  have he : ‖x+y‖ = ‖x-y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,norm_sub_sq_real,h]
    ring
  have ho := hi.centered ((2:ℝ)⁻¹ • (x+y)) ((2:ℝ)⁻¹ • (x+y)) ((2:ℝ)⁻¹ • (x-y))
    (by rw [norm_smul,norm_smul,he])
  rw [show (2:ℝ)⁻¹ • (x+y) + (2:ℝ)⁻¹ • (x+y) = x+y by module,sub_self,
    show (2:ℝ)⁻¹ • (x+y) + (2:ℝ)⁻¹ • (x-y) = x by module,
    show (2:ℝ)⁻¹ • (x+y) - (2:ℝ)⁻¹ • (x-y) = y by module] at ho
  exact ho

lemma invariant_axis {g : V → ℝ} (hc : Continuous g) (hi : Invariant g)
    (u : V) (hu : ‖u‖ = 1) :
    ∃ b : ℝ, ∀ t : ℝ, g (t • u) = g 0 + b*t + ((g normal + g (-normal))/2-g 0)*t^2 := by
  obtain ⟨z,hz,ho⟩ := orthogonal8 hu
  let f (t : ℝ) := g (t • u)
  have hj (s t : ℝ) : f (s+t) + f (s-t) = 2*f s + f t + f (-t) - 2*f 0 := by
    have h := hi.centered (s • u) (t • u) (t • z) (by simp [norm_smul,hu,hz])
    have hk := hi.centered 0 (t • u) (t • z) (by simp [norm_smul,hu,hz])
    have ha := hi.orthogonal (s • u) (t • z) (by simp [real_inner_smul_left,real_inner_smul_right,ho])
    have hb := hi.orthogonal (s • u) (-(t • z))
      (by simp [inner_neg_right,real_inner_smul_left,real_inner_smul_right,ho])
    rw [← add_smul,← sub_smul,sub_eq_add_neg (s • u) (t • z)] at h
    simp only [zero_add,zero_sub] at hk
    simp only [f,neg_smul,zero_smul]
    linarith only [h,hk,ha,hb]
  obtain ⟨b,c,h⟩ := axis_polynomial f (by unfold f; fun_prop) hj
  have hp := h 1
  have hm := h (-1)
  have he := hi.centered 0 u normal (hu.trans norm_normal.symm)
  simp only [f,neg_smul,zero_smul,one_smul,zero_add,zero_sub] at hp hm he
  have hh : c = (g normal + g (-normal))/2-g 0 := by linarith only [hp,hm,he]
  refine ⟨b,fun t => ?_⟩
  simpa only [f,zero_smul,hh] using h t

theorem invariant_polynomial (g : V → ℝ) (hc : Continuous g) (hi : Invariant g) :
    ∃ p : Moments, ∀ v, g v = polynomial p v := by
  obtain ⟨b₀,h₀⟩ := invariant_axis hc hi _ (axis8_norm 0)
  obtain ⟨b₁,h₁⟩ := invariant_axis hc hi _ (axis8_norm 1)
  obtain ⟨b₂,h₂⟩ := invariant_axis hc hi _ (axis8_norm 2)
  let c := (g normal + g (-normal))/2 - g 0
  refine ⟨(g 0,b₂,c,b₀,b₁),fun v => ?_⟩
  let a := v 0 • axis8 0
  let b := v 1 • axis8 1
  let d := v 2 • axis8 2
  have h : a+b+d = v := by
    ext i
    fin_cases i <;> simp [a,b,d,axis8]
  have haxis (i j : Fin 3) (hij : i ≠ j) : ⟪axis8 i, axis8 j⟫ = 0 := by
    rw [axis8_inner]
    simp [axis8,hij]
  have ha : ⟪a,b⟫ = 0 := by
    simp [a,b,real_inner_smul_left,real_inner_smul_right,haxis 0 1 (by decide)]
  have hb : ⟪a+b,d⟫ = 0 := by
    simp [a,b,d,inner_add_left,real_inner_smul_left,real_inner_smul_right,haxis 0 2 (by decide),
      haxis 1 2 (by decide)]
  have ht := hi.orthogonal (a+b) d hb
  rw [h] at ht
  have hr := hi.orthogonal a b ha
  have hn : ‖v‖^2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
    rw [← h,norm_add_sq_real,norm_add_sq_real,hb,ha]
    rw [h]
    simp [a,b,d,norm_smul,axis8_norm,Real.norm_eq_abs]
  change g v = g 0 + b₂ * v 2 + c*‖v‖^2 + b₀ * v 0 + b₁ * v 1
  rw [hn]
  unfold a b d at ht
  unfold a b at hr
  unfold c
  linarith only [hr,ht,h₀ (v 0),h₁ (v 1),h₂ (v 2)]

end Shock.Fredholm
