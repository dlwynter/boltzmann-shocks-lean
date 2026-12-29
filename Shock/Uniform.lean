import Shock.HighStep

/-! Uniform tails and the reduction of the eighth weight to bounded velocities. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {M : ℝ}

theorem UniformWeight8.moments_density (h : UniformWeight8 M) :
    UniformMoments M ∧ NoColdConcentration M := by
  obtain ⟨B,hB,hb⟩ := h
  let C := B * velocityMass + 1
  have hc : 0 < C := by have := velocityMass_nonneg; unfold C; positivity
  have H (m) (hm : m ∈ Icc 1 M) (F) (hf : Profile m F) (x) (k : ℕ) (hk : k ≤ 4) :
      moment k (F x) ≤ C :=
    (hf.moment_le k hk x).trans ((mul_le_mul_of_nonneg_right
      (hf.norm_le hB.le (hb m hm F hf)) velocityMass_nonneg).trans
        (le_add_of_nonneg_right zero_le_one))
  refine ⟨⟨C,hc,fun m hm F hf x => ⟨H m hm F hf x 1 (by decide),H m hm F hf x 4 le_rfl⟩⟩,
    ⟨5/8,C,by norm_num,hc,fun m hm F hf x => ⟨(hf.lower_bounds x).1,?_⟩⟩⟩
  simpa [moment,density] using H m hm F hf x 0 (by decide)

theorem UniformWeight8.tails (h : UniformWeight8 M) : CommonTails M := by
  obtain ⟨R,hr,hs⟩ := h.moments_density.1.high_step
  obtain ⟨B,hB,hb⟩ := h
  let q : ℝ := 31/32
  have hq : 0 < q := by norm_num [q]
  have ht (n : ℕ) : ∃ T : ℝ, 0 < T ∧ ∀ m ∈ Icc 1 M, ∀ F, Profile m F →
      ∀ x v, T ≤ E v → W v * phys (F x) v ≤ q^n * B := by
    induction n with
    | zero =>
      exact ⟨1,one_pos,fun m hm F hf x v _ => by simpa using hb m hm F hf x v⟩
    | succ n ih =>
      obtain ⟨T,hT,ht⟩ := ih
      refine ⟨max R (65536*T),by positivity,?_⟩
      intro m hm F hf x v hv
      rw [pow_succ',mul_assoc]
      exact hs m hm F hf T (q^n * B) (by positivity) (ht m hm F hf) x v
        (max_le_iff.mp hv).1 (max_le_iff.mp hv).2
  intro ε he
  have hl : Tendsto (fun n : ℕ => q^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (by norm_num [q])).mul_const B
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  obtain ⟨T,hT,ht'⟩ := ht n
  exact ⟨T,hT,fun m hm F hf x v hv => (ht' m hm F hf x v hv).trans hn.le⟩

/-- The local bound can contain an arbitrarily small multiple of the
individual norm. The coefficient 1/2 is sufficient. -/
def InteriorBound (M : ℝ) := ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x v, E v ≤ R →
    W v * phys (F x) v ≤ C + ‖F‖/2

theorem UniformMoments.weight_of_interior (h : UniformMoments M) (hi : InteriorBound M) :
    UniformWeight8 M := by
  obtain ⟨R,hr,hs⟩ := h.high_step
  obtain ⟨C,hc,hC⟩ := hi R hr
  refine ⟨2*C,by positivity,?_⟩
  intro m hm F hf x v
  refine (hf.bound x v).trans ?_
  have hle : ‖F‖ ≤ max (C+‖F‖/2) (31/32*‖F‖) := by
    apply hf.norm_le (by positivity)
    intro y w
    rcases le_total (E w) R with hw|hw
    · exact le_max_of_le_left (hC m hm F hf y w hw)
    exact le_max_of_le_right (hs m hm F hf 0 ‖F‖ (norm_nonneg _)
      (fun z u _ => hf.bound z u) y w hw (by linarith))
  rcases le_max_iff.mp hle with h₁|h₂ <;> linarith

/-- A purely local gain estimate, the target of the harmonic analysis. -/
def SmallGain (M : ℝ) := ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x v, E v ≤ R →
    W v * GainV (phys (F x)) v ≤ C + ε * ‖F‖

theorem UniformMoments.weight_of_gain (h : UniformMoments M) (hg : SmallGain M) :
    UniformWeight8 M := by
  obtain ⟨c,hc,hf⟩ := h.floor
  apply h.weight_of_interior
  intro R hr
  obtain ⟨C,hC,hh⟩ := hg R (c/2) hr (half_pos hc)
  refine ⟨C/c,by positivity,?_⟩
  intro m hm F hF x v hv
  obtain ⟨g,hg,hq,hmax⟩ := hF.toSigned.exists_max v
  have hu : W v * GainV (phys g) v ≤ C + c/2*‖F‖ :=
    hF.toSigned.extend_le hg (continuous_const.mul (continuous_gain v)) (fun y => hh m hm F hF y v hv)
  have hl := (le_mul_of_one_le_right hc.le (one_le_bracket v)).trans (hf _ hm _ hF g hg v)
  have hp := mul_nonneg (W_pos v).le (hF.positive_ends _ hg v).le
  have hw := mul_le_mul_of_nonneg_left hl hp
  rw [sub_eq_zero.mp hq] at hu
  refine (mul_le_mul_of_nonneg_left (hmax x) (W_pos v).le).trans ?_
  apply le_of_mul_le_mul_right _ hc
  rw [add_mul,div_mul_cancel₀ _ hc.ne']
  linarith


/-- No separate local maximum bound is required once the common modulus
is available. A positive fixed test supported in a ball controls the offset. -/
theorem UniformMoments.weight_of_holder (h : UniformMoments M) (he : UniformHolder M) :
    UniformWeight8 M := by
  apply h.weight_of_interior
  obtain ⟨B,hB,hb⟩ := h
  let ψ (w : V) := ‖w‖^4 * Real.smoothTransition (4-‖w‖^2)
  have hψ : Continuous ψ :=
    (continuous_norm.pow 4).mul (Real.smoothTransition.continuous.comp (by fun_prop))
  have hs : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:V) 2)
    intro w hw
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hw
    simp [ψ,Real.smoothTransition.zero_of_nonpos (show 4-‖w‖^2 ≤ 0 by nlinarith)]
  have hi := hψ.integrable_of_hasCompactSupport hs (μ := volume)
  let A := ∫ w, ψ w
  have ha : 0 < A := integral_pos_of_integrable_nonneg_nonzero (x := axis 1) hψ hi
    (fun w => mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
    (by norm_num [ψ,Real.smoothTransition.one_of_one_le])
  intro R hR
  obtain ⟨C,hC,hc⟩ := he (R+2) (by positivity)
  let K := C * Real.sqrt (R+2)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨R^4 * (B/A+K),by positivity,?_⟩
  intro m hm F hf x v hv
  have hv' := (norm_le_E _).trans hv
  have H : (phys (F x) v - K) * A ≤ moment 4 (F x) := by
    unfold A moment
    rw [← integral_const_mul]
    apply integral_mono (hi.const_mul _) (moment_integrable 4 le_rfl _)
    intro w
    dsimp only [ψ]
    have hn := hf.nonneg x w
    rcases le_total ‖w‖ 2 with hw|hw
    · have ht := hc m hm F hf x x v w (by linarith) (by linarith)
      have hle : phys (F x) v - K ≤ phys (F x) w := by
        have hh : C * Real.sqrt (|x-x|+‖v-w‖) ≤ K := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by rw [sub_self,abs_zero]; linarith [norm_sub_le v w])) hC.le
        linarith [le_abs_self (phys (F x) v - phys (F x) w)]
      have hu := mul_le_mul hle (Real.smoothTransition.le_one (4-‖w‖^2))
        (Real.smoothTransition.nonneg _) hn
      linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ‖w‖^4)]
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),mul_zero,mul_zero]
    positivity
  have hl : phys (F x) v ≤ B/A+K :=
    sub_le_iff_le_add.mp ((le_div_iff₀ ha).mpr (H.trans (hb m hm F hf x).2))
  exact (mul_le_mul (pow_le_pow_left₀ (E_pos _).le hv 4) hl (hf.nonneg x v)
    (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end Shock
