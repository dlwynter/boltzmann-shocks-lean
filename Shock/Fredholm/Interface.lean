import Shock.Fredholm.Global

/-! Passing between compactness statements. Any continuous choice of
reference path with the prescribed ends gives the same topology.
The implication from compactness through Mach 1 is included. -/
noncomputable section
open Filter Topology Set
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def CompactRelativeTo (r : ℝ → BVelocity) : Prop :=
  ∀ a b : ℝ, 1 < a → a ≤ b →
    IsCompact (Continuation.slab (fun z : State => shock z.1 (r z.1 + z.2.toBCF)) a b)

lemma include_isometry {X : Type*} [NormedAddCommGroup X] :
    Isometry (fun z : ℝ × Decay X => (z.1,z.2.toBCF)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Prod.dist_eq,Prod.dist_eq]
  exact congrArg (max (dist x.1 y.1)) (ZeroAtInftyContinuousMap.isometry_toBCF.dist_eq x.2 y.2)

theorem compact_relative_iff (r : ℝ → BVelocity)
    (hc : ∀ m, 1 < m → ContinuousAt r m)
    (he : ∀ m, 1 < m → Tendsto (r m) atBot (𝓝 (upstream m).M) ∧
      Tendsto (r m) atTop (𝓝 (rightGas m).M)) :
    CompactRelativeTo r ↔ SlabCompact := by
  let plus (z : State) := (z.1,r z.1 + z.2.toBCF)
  let minus (p : ℝ × BVelocity) := (p.1,p.2 - r p.1)
  let S (a b : ℝ) := Continuation.slab (fun z : State => shock z.1 (r z.1 + z.2.toBCF)) a b
  have him (a b : ℝ) (ha : 1 < a) : plus '' S a b = profileSlab a b := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    intro hp
    obtain ⟨hl,hr⟩ := he _ (ha.trans_le hp.1.1)
    obtain ⟨v,hv⟩ := decay_difference (X := Velocity) hp.2.1.1 hp.2.1.2.1 hl hr
    refine ⟨(p.1,v),⟨hp.1,?_⟩,Prod.ext rfl hv⟩
    change shock p.1 (r p.1 + v.toBCF)
    rw [hv]
    exact hp.2
  constructor
  · intro h a b ha hab
    rw [← him a b ha]
    apply (h a b ha hab).image_of_continuousOn
    intro z hz
    have ht := (hc z.1 (ha.trans_le hz.1.1)).comp (continuousAt_fst (p := z))
    have hv := (includePath (X := Velocity)).continuous.continuousAt.comp
      (continuousAt_snd (p := z))
    exact (continuousAt_fst.prodMk (ht.add hv)).continuousWithinAt
  intro h a b ha hab
  apply (include_isometry (X := Velocity)).isEmbedding.isCompact_iff.mpr
  have ht : ContinuousOn minus (profileSlab a b) := by
    intro z hz
    have hr := (hc z.1 (ha.trans_le hz.1.1)).comp (continuousAt_fst (p := z))
    exact (continuousAt_fst.prodMk (continuousAt_snd.sub hr)).continuousWithinAt
  have hu := (h a b ha hab).image_of_continuousOn ht
  rw [← him a b ha,image_image] at hu
  have hm : (fun x => minus (plus x)) = (fun z : State => (z.1,z.2.toBCF)) := by
    funext z
    exact Prod.ext rfl (add_sub_cancel_left _ _)
  rw [hm] at hu
  exact hu

theorem deviationCompact_iff : DeviationCompact ↔ SlabCompact :=
  compact_relative_iff basePath (fun _ hm => (basePath_smooth hm).continuousAt)
    (fun m _ => ⟨(reference_admissible zero_lt_one m).1,
      (reference_admissible zero_lt_one m).2.1⟩)

/-- A compactness theorem on closed slabs starting at the sonic Mach number,
together with rigidity at that endpoint, supplies both inputs. -/
theorem compactness_inputs
    (hc : ∀ b : ℝ, 1 < b → IsCompact (profileSlab 1 b))
    (hu : ∀ F : BVelocity, shock 1 F → F = fixed sonic.M) : SlabCompact ∧ SonicLimit := by
  constructor
  · intro a b ha hab
    have he : profileSlab a b = profileSlab 1 b ∩ {z | a ≤ z.1} := by
      ext p
      exact ⟨fun h => ⟨⟨⟨ha.le.trans h.1.1,h.1.2⟩,h.2⟩,h.1.1⟩,
        fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
    rw [he]
    exact (hc b (ha.trans_le hab)).inter_right (isClosed_Ici.preimage continuous_fst)
  intro r hr
  let T := profileSlab 1 2 ∩ {z | r ≤ ‖z.2 - fixed sonic.M‖}
  have ht : IsCompact T :=
    (hc 2 one_lt_two).inter_right (isClosed_le continuous_const
      (continuous_snd.sub continuous_const).norm)
  have hn : (1:ℝ) ∉ Prod.fst '' T := by
    rintro ⟨⟨m,F⟩,⟨⟨_,hf⟩,hr'⟩,rfl⟩
    change r ≤ ‖F - fixed sonic.M‖ at hr'
    rw [hu F hf,sub_self,norm_zero] at hr'
    exact hr.not_ge hr'
  have hl : ∀ᶠ m in weakMach, m ∉ Prod.fst '' T :=
    Eventually.filter_mono nhdsWithin_le_nhds
      ((ht.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn)
  have hb : ∀ᶠ m in weakMach, m < 2 :=
    Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds one_lt_two)
  filter_upwards [hl,hb,show ∀ᶠ m in weakMach, 1 < m from self_mem_nhdsWithin] with m hm h₂ h₁
  intro F hF
  exact le_of_not_gt fun h => hm ⟨(m,F),⟨⟨⟨h₁.le,h₂.le⟩,hF⟩,h.le⟩,rfl⟩

end Shock.Fredholm
