import Shock.Fredholm.StartingSolution

/-! Transfer the estimate for the weak reference profile to its limiting
operators, keeping the dependence on the Mach number. -/

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Shift each fixed test function to the chosen end. The estimate on the
translated path loses the evaluation term in the limit. Coefficient convergence
is needed only on a bounded window because the test function vanishes at infinity. -/
theorem freezeBound {a D : Y →L[ℝ] Z} {A : ℝ →ᵇ (Y →L[ℝ] Z)} {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) (hA : Tendsto A l (𝓝 D)) (p : Y →L[ℝ] ℝ)
    {C : ℝ} (hc : 0 < C)
    (hest : ∀ z, ‖val a z‖ ≤ C * (‖p (val a z 0)‖ + ‖line a A z‖)) (z : Domain a) :
    ‖val a z‖ ≤ C * ‖line a (frozen D) z‖ := by
  by_contra! bad
  let K := ‖val a z‖ + (‖A‖ + ‖D‖)
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr bad) (C * (‖p‖ + K))
  obtain ⟨R,htail⟩ := spatial_tail (val a z) hδ
  have ha : ∀ᶠ t in l, ‖A t - D‖ < δ :=
    (hA.sub_const D).norm.eventually (gt_mem_nhds (by simpa using hδ))
  have hfar : ∀ᶠ t in l, R ≤ |t| := by
    rcases hl with rfl|rfl
    · exact (eventually_ge_atTop R).mono fun t ht => ht.trans (le_abs_self t)
    · exact (eventually_le_atBot (-R)).mono fun t ht => le_trans (by linarith : R ≤ -t) (neg_le_abs t)
  have : l.NeBot := by rcases hl with rfl|rfl <;> infer_instance
  obtain ⟨c,hcR,hnear⟩ := (hfar.and (window_eventually hl ha R)).exists
  let w := move a (-c) z
  have hu : ‖val a z‖ ≤ ‖val a w‖ := by
    refine sup_le (norm_nonneg _) fun x => ?_
    simpa [w,move_val] using point_le (val a w) (x+c)
  have hp : ‖p (val a w 0)‖ ≤ ‖p‖ * δ := by
    refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [show val a w 0 = val a z (0 + -c) from rfl]
    exact htail _ (by simpa using hcR)
  have hL : ‖line a A w‖ ≤ ‖line a (frozen D) z‖ + K*δ := by
    refine sup_le (by positivity) fun x => ?_
    have he : line a A w x = line a (frozen D) z (x-c) + (A x - D) (val a z (x-c)) := by
      change grad a z (x-c) + A x (val a z (x-c)) =
        grad a z (x-c) + D (val a z (x-c)) + (A x - D) (val a z (x-c))
      rw [sub_apply]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (point_le _ _) (((A x - D).le_opNorm _).trans ?_))
    rcases le_total |x-c| R with hx|hx
    · rw [mul_comm]
      exact mul_le_mul ((point_le _ _).trans (le_add_of_nonneg_right (by positivity)))
        (hnear x hx).le (norm_nonneg _) hk
    · have hD := (norm_sub_le (A x) D).trans (add_le_add (A.norm_coe_le_norm x) le_rfl)
      exact mul_le_mul (hD.trans (le_add_of_nonneg_left (norm_nonneg _)))
        (htail _ hx) (norm_nonneg _) hk
  have hh := (hu.trans (hest w)).trans (mul_le_mul_of_nonneg_left (add_le_add hp hL) hc.le)
  linarith only [hh,hsmall]
end

lemma scaledConstant (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in weakMach,
      1 + ‖ac b‖ / slowRate b m ≤ R/(m-1) := by
  have hs := mul_pos sonicSpeed_pos sigmaStar_pos
  have ht := weak_parameter.add ((tendsto_const_nhds (x := ‖ac b‖)).div
    (rateFactor_limit b hb) hs.ne')
  refine ⟨1 + (0 + ‖ac b‖ / (sonicSpeed*sigmaStar)), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (ge_mem_nhds
    (show 0 + ‖ac b‖ / (sonicSpeed*sigmaStar) < 1 + (0 + ‖ac b‖ / (sonicSpeed*sigmaStar)) by linarith))]
    with m hm he
  have hp := sub_pos.mpr (show 1 < m from hm)
  rw [le_div_iff₀ hp,add_mul,one_mul,slowRate,mul_comm (m-1) (rateFactor b m),
    ← div_div,div_mul_cancel₀ _ hp.ne']
  exact he

-- Keep the inferred type of this specialization, as in PhysicalCriterion.
-- Restating it with the concrete graph instances causes elaboration timeouts.
set_option linter.defProp false in
private def freezeKnown {D : VelocityOp} {A : KineticField} {l : Filter ℝ} :=
  freezeBound (Y := Velocity) (Z := Velocity) (a := transport) (D := D) (A := A) (l := l)

set_option maxHeartbeats 1000000 in
/-- The singular factor is uniform in the test function and in the choice
of end. Here weakMach is the right-hand neighbourhood filter at one. -/
theorem weakEndControl (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m in weakMach,
      ∀ f ∈ ({(upstream m).M, (rightGas m).M} : Set Velocity), ∀ z : KineticDomain,
      ‖position z‖ ≤ K/(m-1) * ‖kinetic (frozenOp (coefficient b f)) z‖ := by
  obtain ⟨C,hC,hsol⟩ := reference_inverse b hb
  obtain ⟨R,hR,hscale⟩ := scaledConstant b hb
  refine ⟨C*R, mul_pos hC hR, ?_⟩
  filter_upwards [self_mem_nhdsWithin,hsol,hscale] with m hm hu hs
  obtain ⟨hk,_,hest⟩ := hu
  have hp := sub_pos.mpr (show 1 < m from hm)
  have hbound (z : KineticDomain) : ‖position z‖ ≤ C*R/(m-1) *
      (‖density (position z 0)‖ + ‖referenceLine b m z‖) := by
    have hd := dataSize_bound b hk (referenceLine b m z)
    have h' : dataSize b (slowRate b m) (referenceLine b m z) (phaseOnGraph z) =
        |phaseOnGraph z| + dataSize b (slowRate b m) (referenceLine b m z) 0 := by
      simp only [dataSize,abs_zero,zero_add,add_assoc]
    rw [Real.norm_eq_abs, show density (position z 0) = phaseOnGraph z from rfl, mul_div_assoc, mul_assoc]
    refine (hest z).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [h',mul_add]
    have hr : 1 ≤ R/(m-1) := (le_add_of_nonneg_right (by positivity)).trans hs
    exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hr)
      (hd.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  have href : Admissible (weakReference b m) (upstream m).M (rightGas m).M :=
    reference_admissible hk m
  have hC' : 0 < C*R/(m-1) := by positivity
  intro f hf z
  rcases Set.mem_insert_iff.mp hf with rfl|hf
  · exact freezeKnown (A := shockField b (weakReference b m)) (.inr rfl)
      (shockField_limit b href.1) density hC' hbound z
  · obtain rfl := Set.mem_singleton_iff.mp hf
    exact freezeKnown (A := shockField b (weakReference b m)) (.inl rfl)
      (shockField_limit b href.2.1) density hC' hbound z

/-- Uniform lower bounds on a compact set of invertible operators. -/
private theorem compactBound {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set ℝ} (hK : IsCompact K) (A : ℝ → X →L[ℝ] Z) (ha : Continuous A)
    (hi : ∀ t ∈ K, (A t).IsInvertible) :
    ∃ C > (0:ℝ), ∀ t ∈ K, ∀ z : X, ‖z‖ ≤ C * ‖A t z‖ := by
  apply hK.induction_on (p := fun s => ∃ C > (0:ℝ), ∀ t ∈ s, ∀ z : X, ‖z‖ ≤ C * ‖A t z‖)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s u hsu ⟨C,hC,h⟩
    exact ⟨C,hC,fun t ht => h t (hsu ht)⟩
  · rintro s u ⟨C,hC,h⟩ ⟨D,hD,k⟩
    refine ⟨max C D,hC.trans_le (le_max_left _ _),fun t ht z => ?_⟩
    rcases ht with ht|ht
    · exact (h t ht z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact (k t ht z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro t ht
    let B := ‖(A t).inverse‖
    have hb : 0 ≤ B := norm_nonneg _
    have hu := (tendsto_iff_norm_sub_tendsto_zero.mp (ha.tendsto t)).const_mul B
    rw [mul_zero] at hu
    refine ⟨{u | B * ‖A u - A t‖ < 1/2},mem_nhdsWithin_of_mem_nhds
      (hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))),2*B+1,by positivity,?_⟩
    intro u h z
    change B * ‖A u - A t‖ < 1/2 at h
    have h₁ : ‖z‖ ≤ B * ‖A t z‖ := by
      have hx := (A t).inverse.le_opNorm (A t z)
      rwa [(hi t ht).inverse_apply_self] at hx
    have h₂ := (norm_sub_le (A u z) ((A u - A t) z)).trans
      (add_le_add le_rfl ((A u - A t).le_opNorm z))
    rw [sub_apply,sub_sub_cancel] at h₂
    linarith only [h₁.trans (mul_le_mul_of_nonneg_left h₂ hb),
      mul_le_mul_of_nonneg_right h.le (norm_nonneg z),norm_nonneg (A u z)]

/-- The corrected line operator with coefficients frozen at a Maxwellian. -/
abbrev endLine (b : Lifting) (f : Velocity) := kinetic (frozenOp (coefficient b f))

lemma endLine_cont (b : Lifting) : Continuous (endLine b) := by
  have he : endLine b = fun f => kinetic (shockField b (constantL f)) := by
    funext f
    have hh : frozenOp (coefficient b f) = shockField b (constantL f) :=
      BoundedContinuousFunction.ext fun x => (shockField_apply b (constantL f) x).symm
    exact congrArg kinetic hh
  rw [he]
  exact (kinetic_cont b).comp constantL.continuous

private theorem compactLine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V) {K : Set ℝ} (hK : IsCompact K)
    (A : ℝ → V →L[ℝ] V) (ha : Continuous (fun m => line a (frozen (A m))))
    (hi : ∀ t ∈ K, InvertibleEnd a (A t)) :
    ∃ C > (0:ℝ), ∀ t ∈ K, ∀ z : Domain a, ‖val a z‖ ≤ C * ‖line a (frozen (A t)) z‖ := by
  obtain ⟨C,hC,h⟩ := compactBound hK (fun t => line a (frozen (A t))) ha hi
  exact ⟨C,hC,fun t ht z => (val_le a z).trans (h t ht z)⟩

-- Infer the concrete graph instances once for both families of end operators.
set_option linter.defProp false in
private def onCompact {K : Set ℝ} (hK : IsCompact K) := compactLine (V := Velocity) transport hK

private theorem away (b : Lifting) (hb : ∀ p, moments (b p) = p) {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ m ∈ Icc a M, ∀ f ∈ ({(upstream m).M,(rightGas m).M} : Set Velocity),
      ∀ z : KineticDomain, ‖position z‖ ≤ C * ‖endLine b f z‖ := by
  have hu (m) (hm : m ∈ Icc a M) : endInvertible (coefficient b (upstream m).M) :=
    (kinetic_constant_iff b (upstream m).active).mpr (end_kernels m (ha.trans_le hm.1) b hb).1
  have hd (m) (hm : m ∈ Icc a M) : endInvertible (coefficient b (rightGas m).M) := by
    have hm' := ha.trans_le hm.1
    rw [rightGas_eq hm'.le]
    exact (kinetic_constant_iff b (downstream m hm'.le).active).mpr (end_kernels m hm' b hb).2
  obtain ⟨U,hU,hu'⟩ := onCompact (isCompact_Icc (a:=a) (b:=M)) (fun m => coefficient b (upstream m).M)
    ((endLine_cont b).comp left_cont) hu
  obtain ⟨D,hD,hd'⟩ := onCompact (isCompact_Icc (a:=a) (b:=M)) (fun m => coefficient b (rightGas m).M)
    ((endLine_cont b).comp right_cont) hd
  refine ⟨U+D,by positivity,fun m hm f hf z => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl|hf
  · exact (hu' m hm z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD.le) (norm_nonneg _))
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact (hd' m hm z).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hU.le) (norm_nonneg _))

/-- Both ends, including the loss of one power of Mach excess at the sonic limit. -/
theorem endControl (b : Lifting) (hb : ∀ p, moments (b p) = p) (M : ℝ) (hM : 1 < M) :
    ∃ C > (0 : ℝ), ∀ m ∈ Ioc 1 M, ∀ f ∈ ({(upstream m).M,(rightGas m).M} : Set Velocity),
      ∀ z : KineticDomain, ‖position z‖ ≤ C/(m-1) * ‖endLine b f z‖ := by
  obtain ⟨K,hK,hw⟩ := weakEndControl b hb
  obtain ⟨a,ha,hw'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
  obtain ⟨A,hA,haway⟩ := away b hb ha M
  let C := K + A*(M-1)
  have hKC : K ≤ C := le_add_of_nonneg_right (mul_nonneg hA.le (sub_nonneg.mpr hM.le))
  refine ⟨C,hK.trans_le hKC,fun m hm f hf z => ?_⟩
  have he := sub_pos.mpr hm.1
  rcases lt_or_ge m a with h|h
  · exact (hw' (show m ∈ Ioo 1 a from ⟨hm.1,h⟩) f hf z).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKC he.le) (norm_nonneg _))
  have h₁ : A ≤ C/(m-1) := (le_div_iff₀ he).mpr
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hm.2 1) hA.le).trans
      (le_add_of_nonneg_left hK.le))
  exact (haway m ⟨h,hm.2⟩ f hf z).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

end Shock.Fredholm.Localization
