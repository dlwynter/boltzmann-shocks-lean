import Shock.PathLimits
import Shock.Equation
import Mathlib.Topology.UniformSpace.Ascoli

/-! From the velocity tails and a modulus on cylinders to local compactness in Y. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open scoped ZeroAtInfty
namespace Shock

def fields (F : Path) : C(ℝ × V, ℝ) :=
  ⟨fun p => phys (F p.1) p.2,
    continuous_phys.comp ((F.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem fields_subseq (F : ℕ → Path) {B : ℝ} (hB : ∀ n x v, |phys (F n x) v| ≤ B)
    (he : Equicontinuous (fun n => ⇑(fields (F n)))) :
    ∃ (i : ℕ → ℕ) (g : C(ℝ × V, ℝ)), StrictMono i ∧
      TendstoLocallyUniformly (fun n => ⇑(fields (F (i n)))) g atTop := by
  let f := fields ∘ F
  have heq : Equicontinuous (fun g : range f => ⇑g.val) := by
    convert he.comp (fun g : range f => g.property.choose) using 1
    funext g x
    exact congrArg (fun z : C(ℝ × V,ℝ) => z x) g.property.choose_spec.symm
  have hemb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(ℝ × V, ℝ) → _) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hc : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(ℝ × V,ℝ) => ⇑g)
      (𝔖 := {K | IsCompact K}) (fun _ hK => hK) hemb
    · intro K _
      exact heq.equicontinuousOn K
    · intro K hK p _
      refine ⟨Icc (-B) B,isCompact_Icc,?_⟩
      rintro _ ⟨k,rfl⟩
      exact abs_le.mp (hB k p.1 p.2)
  obtain ⟨g,_,i,hi,hg⟩ := hc.tendsto_subseq (fun k => subset_closure (mem_range_self k))
  exact ⟨i,g,hi,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg⟩

def Tight (F : ℕ → Path) := ∀ ε > (0:ℝ), ∃ R : ℝ, ∀ n x v, R ≤ E v → |(F n x).val v| ≤ ε

set_option maxHeartbeats 800000 in
theorem Tight.upgrade {F : ℕ → Path} {g : C(ℝ × V,ℝ)} (ht : Tight F)
    (hl : TendstoLocallyUniformly (fun n => ⇑(fields (F n))) g atTop)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x v, |(F n x).val v| ≤ B) :
    ∃ G : Path, LocalLimit F G := by
  have hp (x : ℝ) (v : V) :
      Tendsto (fun n => (F n x).val v) atTop (𝓝 (W v * g (x,v))) := by
    have h := hl.tendsto_comp (g := fun _ => (x,v)) g.continuous.continuousAt tendsto_const_nhds
    change Tendsto (fun n => phys (F n x) v) atTop (𝓝 (g (x,v))) at h
    simpa only [weighted_phys] using h.const_mul (W v)
  have hzero (x : ℝ) : Tendsto (fun v => W v * g (x,v)) (cocompact V) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨R,hR⟩ := ht _ (half_pos he)
    filter_upwards [tendsto_E.eventually (eventually_ge_atTop R)] with v hv
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (le_of_tendsto' (hp x v).abs (fun n => hR n x v hv)).trans_lt (half_lt_self he)
  let G : ℝ → Y := fun x =>
     { toFun := fun v => W v * g (x,v)
       continuous_toFun := by unfold W E; fun_prop
       zero_at_infty' := hzero x }
  have hc : TendstoLocallyUniformly (fun n => ⇑(F n)) G atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    obtain ⟨R,hR⟩ := ht _ (show 0 < ε/4 by positivity)
    let L := Metric.closedBall (0:V) R
    have hL : IsCompact L := isCompact_closedBall _ _
    obtain ⟨C,hC⟩ := hL.bddAbove_image (f := W) (by unfold W E; fun_prop)
    obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt (half_pos he) C
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hl _ (hK.prod hL)) δ hδ] with n hn x hx
    apply lt_of_le_of_lt _ (half_lt_self he)
    refine dist_le_coord (half_pos he).le fun v => ?_
    by_cases hv : R ≤ E v
    · have h₁ : |(G x).val v| ≤ ε/4 := le_of_tendsto' (hp x v).abs (fun k => hR k x v hv)
      exact (abs_sub _ _).trans (by linarith [hR n x v hv])
    have hv' : v ∈ L := by
      rw [show L = Metric.closedBall (0:V) R from rfl,Metric.mem_closedBall,dist_zero_right]
      exact (norm_le_E _).trans (le_of_not_ge hv)
    have hdist := hn (x,v) ⟨hx,hv'⟩
    rw [Real.dist_eq] at hdist
    change |W v * g (x,v) - (F n x).val v| ≤ _
    rw [← weighted_phys, ← mul_sub, abs_mul,abs_of_pos (W_pos v)]
    exact ((mul_le_mul (hC ⟨v,hv',rfl⟩) hdist.le (abs_nonneg _)
      ((W_pos _).le.trans (hC ⟨v,hv',rfl⟩))).trans hd.le)
  have hg (x) : ‖G x‖ ≤ B := by
    change ‖(G x).val.toBCF‖ ≤ B
    apply (BoundedContinuousFunction.norm_le hB).mpr
    intro v
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' (hp x v).abs fun n => hb n x v
  let H : Path := BoundedContinuousFunction.mkOfBound ⟨G,hc.continuous
    (Eventually.of_forall fun n => (F n).continuous).frequently⟩ (B+B) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le (G x) (G y)).trans (add_le_add (hg _) (hg _)))
  exact ⟨H,hc⟩

theorem holder_equicontinuous {M : ℝ} (h : UniformHolder M) {m : ℕ → ℝ} {F : ℕ → Path}
    (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n)) :
    Equicontinuous (fun n => ⇑(fields (F n))) := by
  intro p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε he
  let R := ‖p.2‖ + 1
  obtain ⟨C,_,hC⟩ := h R (by unfold R; positivity)
  have ht : Continuous (fun q : ℝ × V => C * Real.sqrt (|p.1-q.1| + ‖p.2-q.2‖)) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show C * Real.sqrt (|p.1-p.1| + ‖p.2-p.2‖) < ε by simpa)),
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖p.2‖ < R by unfold R; linarith))] with q hq hv n
  rw [Real.dist_eq]
  exact (hC _ (hm n) _ (hf n) _ _ _ _ (by unfold R; linarith) hv.le).trans_lt hq

theorem extract_paths {M : ℝ} (hB : UniformWeight8 M) (ht : CommonTails M) (he : UniformHolder M)
    {m : ℕ → ℝ} {F : ℕ → Path} (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n)) :
    ∃ (i : ℕ → ℕ) (G : Path), StrictMono i ∧ LocalLimit (F ∘ i) G := by
  obtain ⟨B,hB,hb⟩ := hB
  have hw (n x v) : |(F n x).val v| ≤ B := by
    rw [← weighted_abs,abs_of_nonneg ((hf n).nonneg _ _)]
    exact hb _ (hm n) _ (hf n) x v
  have hb' (n x v) : |phys (F n x) v| ≤ B :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_W v)).trans ((weighted_abs _ _).trans_le (hw n x v))
  obtain ⟨i,g,hi,hg⟩ := fields_subseq F hb' (holder_equicontinuous he hm hf)
  have ht' : Tight (F ∘ i) := by
    intro ε hε
    obtain ⟨R,_,hR⟩ := ht ε hε
    refine ⟨R,fun n x v hv => ?_⟩
    simp only [Function.comp_apply,← weighted_abs,abs_of_nonneg ((hf (i n)).nonneg x v)]
    exact hR _ (hm _) _ (hf _) _ _ hv
  obtain ⟨G,hG⟩ := ht'.upgrade hg hB.le fun n => hw (i n)
  exact ⟨i,G,hi,hG⟩

end Shock
