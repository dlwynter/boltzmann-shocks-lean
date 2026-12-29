import Shock.Fredholm.Exhaustive
import Shock.Fredholm.PhiDerivative
import Shock.Fredholm.ResidualZero
import Shock.Fredholm.Continuation.Crossing

/-! The continuation theorem for hard spheres. Only compactness of the
nonnegative centered shock sets on Mach slabs and their sonic limit
are external inputs. The regular starting fiber is constructed here. -/
noncomputable section
open Filter Topology Set
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

theorem physical_open (b : Lifting) (hb : ∀ p, moments (b p) = p) {z : State}
    (hm : 1 < z.1) (hz : physicalZero z) :
    ∀ᶠ y in 𝓝 z, Phi b y = 0 → physicalZero y := by
  obtain ⟨δ,hd,h⟩ := shock.isolated hz
  have ht := Metric.tendsto_nhds.mp (reconstruct_cont hm).tendsto _ hd
  filter_upwards [ht,(continuous_fst.continuousAt (x := z)).eventually (lt_mem_nhds hm)]
    with y hy hp
  rw [dist_eq_norm] at hy
  exact fun he => h ((Phi_zero b hb hp).mp he) hy.le

lemma decay_difference {X : Type*} [NormedAddCommGroup X] {F G : BPath X} {l r : X}
    (hl : Tendsto F atBot (𝓝 l)) (hr : Tendsto F atTop (𝓝 r))
    (hl' : Tendsto G atBot (𝓝 l)) (hr' : Tendsto G atTop (𝓝 r)) :
    ∃ v : Decay X, G + v.toBCF = F := by
  let v : Decay X := ⟨⟨fun x => F x - G x,F.continuous.sub G.continuous⟩,by
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    exact ⟨by simpa using! hl.sub hl',by simpa using! hr.sub hr'⟩⟩
  exact ⟨v,BoundedContinuousFunction.ext fun x => add_sub_cancel (G x) (F x)⟩

lemma exists_deviation {m : ℝ} {F : BVelocity} (h : shock m F) :
    ∃ v : KineticPath, reconstruct (m,v) = F := by
  obtain ⟨hl,hr,_⟩ := reference_admissible zero_lt_one m
  exact decay_difference (X := Velocity) h.1.1 h.1.2.1 hl hr

lemma reconstruct_inj {m : ℝ} {u w : KineticPath}
    (h : reconstruct (m,u) = reconstruct (m,w)) : u = w := by
  have he : u.toBCF = w.toBCF := add_left_cancel (a := basePath m) h
  exact ZeroAtInftyContinuousMap.ext fun x => DFunLike.congr_fun he x

def DeviationCompact : Prop :=
  ∀ a b : ℝ, 1 < a → a ≤ b → IsCompact (Continuation.slab physicalZero a b)

theorem global_existence (hc : DeviationCompact) (hs : SonicLimit) {n : ℝ} (hn : 1 < n) :
    ∃ F : BVelocity, shock n F ∧ ∀ x, StrictlyPositive (F x) := by
  let b := sonic.liftMoments
  have hb : ∀ p, moments (b p) = p := sonic.lift_apply
  obtain ⟨a,⟨ha,han⟩,F,hF,_,hi,hu⟩ := starting_below hs b hb hn
  obtain ⟨w,hw⟩ := exists_deviation hF
  have hs₀ : physicalZero (a,w) := by
    change shock a (reconstruct (a,w))
    rw [hw]
    exact hF
  have hpart : ((fderiv ℝ (Phi b) (a,w)).comp
      (ContinuousLinearMap.inr ℝ ℝ KineticPath)).IsInvertible := by
    rw [Phi_partial b (z := (a,w)) ha]
    unfold partialPhi
    rw [hw]
    exact hi
  have huniq : ∀ u, physicalZero (a,u) → u = w :=
    fun u h => reconstruct_inj ((hu _ h).trans hw.symm)
  have hm (z : State) (hz : z ∈ Continuation.slab physicalZero a n) : 1 < z.1 :=
    ha.trans_le hz.1.1
  obtain ⟨v,hv⟩ := Continuation.crossing (X := KineticPath) (F := Target) (f := Phi b)
    han (hc a n ha han.le) (fun z hz => (Phi_zero b hb (hm z hz)).mpr hz.2.1)
    (fun z hz => Phi_index b hb (hm z hz) hz.2)
    (fun z hz => physical_open b hb (hm z hz) hz.2) hs₀ huniq hpart
  exact ⟨_,hv,shock.positive hv⟩

end Shock.Fredholm
