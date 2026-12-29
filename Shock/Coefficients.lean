import Shock.Advection

/-! Coefficients for the finite-rank correction after multiplication
by the normal velocity. Collective compactness is enough. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


open scoped Pointwise
abbrev Correction := ℝ → Shock.Z →L[ℝ] Shock.Z

def WithEnds {X : Type} [MetricSpace X] (f : ℝ → X) :=
  Continuous f ∧ ∃ a b, Tendsto f atBot (𝓝 a) ∧ Tendsto f atTop (𝓝 b)

theorem WithEnds.compact {X : Type} [MetricSpace X] {f : ℝ → X} (h : WithEnds f) :
    IsCompact (closure (range f)) := by
  obtain ⟨hc,a,b,ha,hb⟩ := h
  have hk := compact_ends hc ha hb
  exact hk.of_isClosed_subset isClosed_closure (closure_minimal (by grind) hk.isClosed)

structure Collective (R : Correction) : Prop where
  cont : Continuous R
  images : ∀ B : ℝ, ∃ K : Set Shock.Z, IsCompact K ∧ ∀ x z, ‖z‖ ≤ B → R x z ∈ K

theorem Collective.bound {R : Correction} (h : Collective R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖R x‖ ≤ C := by
  obtain ⟨K,hK,hk⟩ := h.images 1
  obtain ⟨C,hc⟩ := hK.bddAbove_image continuous_norm.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun x => ContinuousLinearMap.opNorm_le_of_unit_norm
    (le_max_left _ _) (fun z hz => (hc (mem_image_of_mem _ (hk x z hz.le))).trans (le_max_right _ _))⟩

theorem Collective.add {R S : Correction} (hr : Collective R) (hs : Collective S) :
    Collective (R+S) := by
  refine ⟨hr.cont.add hs.cont,fun B => ?_⟩
  obtain ⟨K,hK,hk⟩ := hr.images B
  obtain ⟨L,hL,hl⟩ := hs.images B
  exact ⟨K+L,hK.add hL,fun x z hz =>
    Set.mem_add.mpr ⟨_,hk x z hz,_,hl x z hz,rfl⟩⟩

theorem collective_zero : Collective 0 :=
  ⟨continuous_const,fun _ => ⟨{0},isCompact_singleton,fun _ _ _ => rfl⟩⟩

abbrev Functional := Shock.Z →L[ℝ] ℝ
def rankOne (d : ℝ → Shock.Z) (l : ℝ → Functional) : Correction :=
  fun x => (l x).smulRight (d x)

theorem collective_one {d : ℝ → Shock.Z} {l : ℝ → Functional}
    (hd : WithEnds d) (hl : WithEnds l) : Collective (rankOne d l) := by
  refine ⟨((ContinuousLinearMap.smulRightL ℝ Shock.Z Shock.Z).continuous.comp hl.1).clm_apply hd.1,
    fun B => ?_⟩
  obtain ⟨L,hL⟩ := hl.compact.bddAbove_image continuous_norm.continuousOn
  let K := Icc (-(L*B)) (L*B) ×ˢ closure (range d)
  have hk : IsCompact K := isCompact_Icc.prod hd.compact
  refine ⟨_,hk.image (show Continuous (fun p : ℝ × Shock.Z => p.1 • p.2) by fun_prop),
    fun x z hz => ⟨(l x z,d x),⟨?_,subset_closure (mem_range_self x)⟩,rfl⟩⟩
  have hu : ‖l x‖ ≤ L := hL (mem_image_of_mem _ (subset_closure (mem_range_self x)))
  exact abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (((l x).le_opNorm _).trans
    (mul_le_mul hu hz (norm_nonneg _) ((norm_nonneg _).trans hu))))

def finiteCorrection {n : ℕ} (d : Fin n → ℝ → Shock.Z) (l : Fin n → ℝ → Functional) :
    Correction := ∑ j, rankOne (d j) (l j)

theorem collective_finite {n : ℕ} {d : Fin n → ℝ → Shock.Z} {l : Fin n → ℝ → Functional}
    (hd : ∀ j, WithEnds (d j)) (hl : ∀ j, WithEnds (l j)) :
    Collective (finiteCorrection d l) := by
  suffices ∀ s : Finset (Fin n), Collective (∑ j ∈ s, rankOne (d j) (l j)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using collective_zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (collective_one (hd j) (hl j)).add ih

theorem finiteCorrection_apply {n : ℕ} (d : Fin n → ℝ → Shock.Z) (l : Fin n → ℝ → Functional)
    (x : ℝ) (z : Shock.Z) :
    finiteCorrection d l x z = ∑ j, (l j x z) • d j x := by
  rw [finiteCorrection,Finset.sum_apply,sum_apply]; rfl

end Shock

