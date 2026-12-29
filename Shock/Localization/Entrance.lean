import Shock.Assembly
import Shock.Fredholm.Exhaustive

/-! Entry into a small neighbourhood of either end on the scale 1/(m-1).
The weak regime uses the explicit joining profile and exhaustive uniqueness.
Away from the sonic limit we use compactness of the centred family. -/

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Orientation s points from the shock centre toward the Maxwellian f. -/
def Facing (m s : ℝ) (f : Velocity) : Prop :=
  (s = -1 ∧ f = (upstream m).M) ∨ (s = 1 ∧ f = (rightGas m).M)

theorem Facing.sign {m s : ℝ} {f : Velocity} (h : Facing m s f) : |s| = 1 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem Facing.mem {m s : ℝ} {f : Velocity} (h : Facing m s f) :
    f ∈ ({(upstream m).M,(rightGas m).M} : Set Velocity) := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

theorem step_exp (k x : ℝ) : step k x ≤ Real.exp (k*x) := by
  have h := (inv_le_inv₀ (by positivity : 0 < 1 + Real.exp (-(k*x)))
    (Real.exp_pos (-(k*x)))).mpr (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  simpa only [step,Real.exp_neg,inv_inv] using h

lemma reflected_step (k x : ℝ) : 1 - step k x = step k (-x) := by
  rw [step,step,mul_neg,neg_neg,Real.exp_neg]
  have := Real.exp_pos (k*x)
  field_simp
  ring

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma blend_distance (k x : ℝ) (u v : X) :
    ‖blend k u v x - u‖ = step k x * ‖v-u‖ ∧
    ‖blend k u v x - v‖ = step k (-x) * ‖v-u‖ := by
  rw [blend_affine,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (step_pos _ _).le]
  refine ⟨rfl,?_⟩
  rw [← reflected_step,show u + step k x • (v-u) - v = -((1-step k x) • (v-u)) by module,
    norm_neg,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (step_lt k x).le)]

omit [NormedSpace ℝ X] in
lemma shift_bound (u v w : X) : ‖u-w‖ ≤ ‖v-w‖ + ‖u-v‖ := by
  rw [add_comm]
  simpa only [dist_eq_norm] using dist_triangle u v w
end

lemma reference_distance {m s : ℝ} {f : Velocity} (hf : Facing m s f) (k x : ℝ) :
    ‖reference k m x - f‖ = step k (-(s*x)) * ‖chord m‖ := by
  have h := blend_distance (X := Velocity) k x (upstream m).M (rightGas m).M
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [neg_one_mul,neg_neg]; exact h.1
  rw [one_mul]; exact h.2

/-- A global size bound and small relative error far enough along either ray. -/
def Entry (η A D m : ℝ) : Prop :=
  ∀ F : BVelocity, shock m F → ∀ s f, Facing m s f → ∀ x,
    ‖F x - f‖ ≤ A*(m-1) ∧ (D ≤ (m-1)*(s*x) → ‖F x - f‖ ≤ η*(m-1))

private lemma chooseDistance {c η B : ℝ} (hc : 0 < c) (he : 0 < η) :
    ∃ D > (0:ℝ), Real.exp (-(c*D))*B ≤ η/2 := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)).mul_const B
  rw [zero_mul] at ht
  exact ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (ge_mem_nhds (half_pos he)))).exists

theorem weakEntry (b : Lifting) (hb : ∀ p, moments (b p) = p) {η : ℝ} (hη : 0 < η) :
    ∃ A > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ m in weakMach, Entry η A D m := by
  obtain ⟨B,hB,hdir⟩ := limit_bound (X := Velocity) direction_limit
  obtain ⟨U,hU,hstart⟩ := starting_shock b hb
  let c := sonicSpeed*sigmaStar/2
  have hc : 0 < c := half_pos (mul_pos sonicSpeed_pos sigmaStar_pos)
  have hr := (rateFactor_limit b hb).eventually
    (le_mem_nhds (half_lt_self (mul_pos sonicSpeed_pos sigmaStar_pos)))
  obtain ⟨D,hD,hsmall⟩ := chooseDistance (B := B) hc hη
  refine ⟨B+η/2,by positivity,D,hD,?_⟩
  have he := weak_parameter.const_mul U
  rw [mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,hdir,hr,hstart,
    exhaustive_weak Shock.Assembly.sonic_limit_full b hb,he.eventually (ge_mem_nhds (half_pos hη))]
    with m hm hB' hr' hstart' huniq hrem
  have hm' : 1 < m := hm
  have he' := sub_pos.mpr hm'
  obtain ⟨z,hz,hF,_,_⟩ := hstart'
  obtain ⟨G,_,_,_,hu⟩ := huniq
  intro F h s f hf x
  have hf' := (hu F h).trans (hu _ hF).symm
  have hcorr : ‖F x - weakReference b m x‖ ≤ η/2*(m-1) := by
    rw [hf']
    change ‖weakReference b m x + position z x - weakReference b m x‖ ≤ _
    rw [show weakReference b m x + position z x - weakReference b m x = position z x by abel]
    refine (point_le _ _).trans (hz.trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrem he'.le
  have hdiff : ‖F x - f‖ ≤ step (slowRate b m) (-(s*x)) * (B*(m-1)) + η/2*(m-1) := by
    have hch : ‖chord m‖ ≤ B*(m-1) := by
      rw [← chord_eq hm',norm_smul,Real.norm_of_nonneg he'.le,mul_comm B]
      exact mul_le_mul_of_nonneg_left hB' he'.le
    have hh := shift_bound (X := Velocity) (F x) (weakReference b m x) f
    rw [weakReference,reference_distance hf] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hch (step_pos _ _).le) hcorr)
  constructor
  · rw [add_mul]
    exact hdiff.trans (add_le_add (mul_le_of_le_one_left (by positivity) (step_lt _ _).le) le_rfl)
  intro hx
  have hs' : c*D ≤ slowRate b m * (s*x) := by
    rw [slowRate,mul_comm (m-1),mul_assoc]
    exact mul_le_mul hr' hx hD.le (hc.le.trans hr')
  have hstep : step (slowRate b m) (-(s*x)) ≤ Real.exp (-(c*D)) :=
    (step_exp _ _).trans (Real.exp_le_exp.mpr (by rw [mul_neg]; exact neg_le_neg hs'))
  refine hdiff.trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only
    [(mul_le_mul_of_nonneg_right hstep hB.le).trans hsmall]) he'.le

/-- Convergence at an end is uniform over compact families in the supremum norm. -/
private lemma compactTail {X : Type*} [NormedAddCommGroup X] {K : Set (BPath X)}
    (hk : IsCompact K) {l : Filter ℝ} (ht : ∀ H ∈ K, Tendsto H l (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in l, ∀ H ∈ K, ‖H x‖ ≤ r := by
  apply hk.induction_on (p := fun S => ∀ᶠ x in l, ∀ H ∈ S, ‖H x‖ ≤ r)
  · simp
  · intro S T h hp
    exact hp.mono fun _ hx H hH => hx H (h hH)
  · intro S T h g
    filter_upwards [h,g] with x h₁ h₂ H hH
    exact hH.elim (h₁ _) (h₂ _)
  · intro H hH
    refine ⟨Metric.ball H (r/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)),?_⟩
    filter_upwards [(ht H hH).norm.eventually
      (gt_mem_nhds (show ‖(0:X)‖ < r/2 by simpa using half_pos hr))] with x hx G hg
    have h : ‖G-H‖ < r/2 := by rwa [← dist_eq_norm]
    have hd : ‖G x - H x‖ < r/2 := ((G-H).norm_coe_le_norm x).trans_lt h
    linarith only [norm_le_norm_sub_add (G x) (H x),hx,hd]

private lemma familyTail {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set (ℝ × BPath X)} (hs : IsCompact S) {r : ℝ} (hr : 0 < r)
    {l : Filter ℝ} (g : ℝ → X) (hg : Continuous g)
    (ht : ∀ p ∈ S, Tendsto p.2 l (𝓝 (g p.1))) :
    ∃ A > (0:ℝ), (∀ p ∈ S, ∀ x, ‖p.2 x - g p.1‖ ≤ A) ∧
      ∀ᶠ x in l, ∀ p ∈ S, ‖p.2 x - g p.1‖ ≤ r := by
  let T := fun p : ℝ × BPath X => p.2 - constantL (g p.1)
  have hc : Continuous T := continuous_snd.sub
    ((constantL (X := X)).continuous.comp (hg.comp continuous_fst))
  have hk := hs.image hc
  have hlim (H) (hH : H ∈ T '' S) : Tendsto H l (𝓝 0) := by
    obtain ⟨p,hp,rfl⟩ := hH
    have hh := (ht p hp).sub_const (g p.1)
    rw [sub_self] at hh
    exact hh
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  refine ⟨|A|+1,by positivity,fun p hp x => ?_,?_⟩
  · exact ((T p).norm_coe_le_norm x).trans ((hA _ (mem_image_of_mem T hp)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [compactTail (X := X) hk hlim hr] with x hx p hp
  exact hx _ (mem_image_of_mem T hp)

-- Infer the weighted path instances once for both limits.
set_option linter.defProp false in
private def slabTail {a M r : ℝ} (ha : 1 < a) (haM : a ≤ M) (hr : 0 < r)
    {l : Filter ℝ} := familyTail (X := Velocity) (Shock.Assembly.slab_compact a M ha haM) hr (l := l)

theorem awayEntry {η a M : ℝ} (hη : 0 < η) (ha : 1 < a) (haM : a ≤ M) :
    ∃ A > (0:ℝ), ∃ D > (0:ℝ), ∀ m ∈ Icc a M, Entry η A D m := by
  have he := sub_pos.mpr ha
  have hr := mul_pos hη he
  obtain ⟨U,hU,hu,hleft⟩ := slabTail ha haM hr (l := atBot) _ left_cont (fun _ h => h.2.1.1)
  obtain ⟨V,hV,hv,hright⟩ := slabTail ha haM hr (l := atTop) _ right_cont (fun _ h => h.2.1.2.1)
  obtain ⟨L,hL⟩ := eventually_atBot.mp hleft
  obtain ⟨R,hR⟩ := eventually_atTop.mp hright
  let T := |L|+|R|+1
  have ht : 0 < T := by unfold T; positivity
  refine ⟨(U+V)/(a-1),by positivity,(M-1)*T,mul_pos (sub_pos.mpr (ha.trans_le haM)) ht,?_⟩
  intro m hm F hF s f hf x
  have hma := sub_le_sub_right hm.1 1
  have hs : U+V ≤ (U+V)/(a-1)*(m-1) := by
    exact (div_mul_cancel₀ (U+V) he.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hma (by positivity))
  constructor
  · apply le_trans _ hs
    rcases hf with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (hu (m,F) ⟨hm,hF⟩ x).trans (le_add_of_nonneg_right hV.le)
    exact (hv (m,F) ⟨hm,hF⟩ x).trans (le_add_of_nonneg_left hU.le)
  intro hx
  have htx : T ≤ s*x := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right (sub_le_sub_right hm.2 1) ht.le).trans hx) (he.trans_le hma)
  apply le_trans _ (mul_le_mul_of_nonneg_left hma hη.le)
  unfold T at htx
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hL x (by linarith [neg_le_abs L,abs_nonneg R]) (m,F) ⟨hm,hF⟩
  exact hR x (by linarith [le_abs_self R,abs_nonneg L]) (m,F) ⟨hm,hF⟩

lemma Entry.enlarge {η A D m A' D' : ℝ} (h : Entry η A D m) (hm : 1 < m)
    (ha : A ≤ A') (hd : D ≤ D') : Entry η A' D' m := by
  intro F hF s f hf x
  obtain ⟨h₁,h₂⟩ := h F hF s f hf x
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hm.le)),fun hx => h₂ (hd.trans hx)⟩

theorem uniformEntry {η M : ℝ} (hη : 0 < η) (hM : 1 < M) :
    ∃ A > (0:ℝ), ∃ D > (0:ℝ), ∀ m ∈ Ioc 1 M, Entry η A D m := by
  obtain ⟨U,hU,L,hL,hw⟩ := weakEntry sonic.liftMoments sonic.lift_apply hη
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
  obtain ⟨V,hV,R,hR,hs⟩ := awayEntry hη (lt_min ha hM) (min_le_right _ _)
  refine ⟨max U V,hU.trans_le (le_max_left _ _),max L R,hL.trans_le (le_max_left _ _),?_⟩
  intro m hm
  rcases lt_or_ge m a with hm'|hm'
  · exact Entry.enlarge (h (show m ∈ Ioo 1 a from ⟨hm.1,hm'⟩)) hm.1
      (le_max_left _ _) (le_max_left _ _)
  exact (hs m ⟨(min_le_left _ _).trans hm',hm.2⟩).enlarge hm.1 (le_max_right _ _) (le_max_right _ _)

end Shock.Fredholm.Localization
