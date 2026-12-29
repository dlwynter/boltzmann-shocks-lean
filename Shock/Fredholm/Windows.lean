import Shock.Fredholm.Cutoff

/-! A spatial partition with slow, bounded derivatives, acting on both
the source space and the degenerate transport graph. -/
noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction ContDiff
namespace Shock.Fredholm

structure Window where
  f : ℝ →ᵇ ℝ
  d : ℝ →ᵇ ℝ
  deriv : ∀ x, HasDerivAt f (d x) x

theorem ramp (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (p : Window) (T : ℝ), (∀ x, x ≤ R → p.f x = 0) ∧ (∀ x, T ≤ x → p.f x = 1) ∧
      (∀ x, ‖p.f x‖ ≤ 1) ∧ ∀ x, ‖p.d x‖ ≤ η := by
  let b := Real.smoothTransition
  have hb : ContDiff ℝ 1 b := Real.smoothTransition.contDiff
  have hs : HasCompactSupport (deriv b) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
    intro t ht
    rcases not_and_or.mp ht with h | h
    · have he : b =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
        (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
      rw [he.deriv_eq,deriv_const]
    · have he : b =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) :=
        (lt_mem_nhds (lt_of_not_ge h)).mono fun _ hx => Real.smoothTransition.one_of_one_le hx.le
      rw [he.deriv_eq,deriv_const]
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous (hb.continuous_deriv le_rfl)
  obtain ⟨r,hr,hsmall⟩ := exists_pos_mul_lt hη C
  let s := fun t : ℝ => (t-R)*r
  have hc : Continuous s := by unfold s; fun_prop
  have hf (x : ℝ) : ‖b (s x)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hd (x : ℝ) : ‖deriv b (s x)*r‖ ≤ η := by
    rw [norm_mul, Real.norm_eq_abs r, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (hC _) hr.le).trans hsmall.le
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (b ∘ s) (hb.continuous.comp hc) 1 hf
  let d := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => deriv b (s x)*r)
    (((hb.continuous_deriv le_rfl).comp hc).mul continuous_const) η hd
  have he (x : ℝ) : HasDerivAt f (d x) x := by
    have hx : HasDerivAt s r x := by
      simpa using (((hasDerivAt_id' x).sub_const R).mul_const r)
    exact ((hb.differentiable (by simp) _).hasDerivAt).comp _ hx
  refine ⟨⟨f,d,he⟩,R+1/r,?_,?_,hf,hd⟩
  · exact fun x hx => Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le)
  · intro x hx
    exact Real.smoothTransition.one_of_one_le ((div_le_iff₀ hr).mp (by linarith : 1/r ≤ x-R))

theorem windows (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ p m z : Window, (∀ t, p.f t + m.f t + z.f t = 1) ∧
      (∀ t, t ≤ R → p.f t = 0) ∧ (∀ t, -R ≤ t → m.f t = 0) ∧
      HasCompactSupport z.f ∧ (∀ t, ‖p.f t‖ ≤ 1) ∧ (∀ t, ‖m.f t‖ ≤ 1) ∧
      (∀ t, ‖p.d t‖ ≤ η) ∧ (∀ t, ‖m.d t‖ ≤ η) ∧ (∀ t, ‖z.d t‖ ≤ η) := by
  obtain ⟨p,T,hp,hp',hf,hd⟩ := ramp R (half_pos hη)
  let m : Window :=
    { f := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => p.f (-t))
        (p.f.continuous.comp continuous_id.neg) 1 (fun t => hf (-t))
      d := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => -p.d (-t))
        (p.d.continuous.comp continuous_id.neg).neg (η/2) (fun t => by
          rw [norm_neg]; exact hd _)
      deriv := fun t => by
        have he := (p.deriv (-t)).comp t (hasDerivAt_id' t).neg
        rw [mul_neg_one] at he
        exact he }
  let z : Window :=
    { f := BoundedContinuousFunction.const ℝ 1 - (p.f + m.f)
      d := -(p.d + m.d)
      deriv := fun t => by
        exact ((p.deriv t).add (m.deriv t)).const_sub 1 }
  refine ⟨p,m,z,fun t => add_sub_cancel _ _, hp,
    fun t ht => hp (-t) (by linarith), ?_,hf, fun t => hf (-t),
    fun t => (hd _).trans (half_le_self hη.le), ?_, ?_⟩
  · apply HasCompactSupport.intro (isCompact_Icc (a := -(max T (-R))) (b := max T (-R)))
    intro t ht
    change 1 - (p.f t + p.f (-t)) = 0
    have h₁ := le_max_left T (-R)
    have h₂ := le_max_right T (-R)
    rcases not_and_or.mp ht with h | h
    · rw [hp t (by linarith), hp' (-t) (by linarith),zero_add,sub_self]
    · rw [hp (-t) (by linarith), hp' t (by linarith),add_zero,sub_self]
  · intro t
    change ‖-p.d (-t)‖ ≤ η
    rw [norm_neg]
    exact (hd _).trans (half_le_self hη.le)
  · intro t
    change ‖-(p.d t + -p.d (-t))‖ ≤ η
    rw [norm_neg]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hd t,hd (-t)])

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def scale (f : ℝ →ᵇ ℝ) : C₀(ℝ,Y) →L[ℝ] C₀(ℝ,Y) :=
  mult (BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x • ContinuousLinearMap.id ℝ Y)
    (f.continuous.smul continuous_const) (‖f‖ * ‖ContinuousLinearMap.id ℝ Y‖)
    (fun x => (norm_smul_le (f x) (ContinuousLinearMap.id ℝ Y)).trans
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))))

@[simp] theorem scale_apply (f : ℝ →ᵇ ℝ) (u : C₀(ℝ,Y)) (t : ℝ) :
    scale f u t = f t • u t := rfl

def cut (a : Y →L[ℝ] Z) (p : Window) : Domain a →L[ℝ] Domain a :=
  let d := (scale p.f).comp (grad a) +
    (scale p.d).comp ((mult (BoundedContinuousFunction.const ℝ a)).comp (val a))
  (((scale p.f).comp (val a)).prod d).codRestrict (graph a) (by
    intro h t
    change HasDerivAt (fun x => a (p.f x • val a h x))
      (p.f t • grad a h t + p.d t • a (val a h t)) t
    simp only [map_smul]
    exact (p.deriv t).smul (graph_deriv a h t))

@[simp] theorem cut_val (a : Y →L[ℝ] Z) (p : Window) (h : Domain a) (t : ℝ) :
    val a (cut a p h) t = p.f t • val a h t := rfl

@[simp] theorem cut_grad (a : Y →L[ℝ] Z) (p : Window) (h : Domain a) (t : ℝ) :
    grad a (cut a p h) t = p.f t • grad a h t + p.d t • a (val a h t) := rfl

end Shock.Fredholm
