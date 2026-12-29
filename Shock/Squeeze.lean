import Shock.Entropy
import Shock.PathLimits

/-! Entire limits, sonic convergence and the two moving spatial tails.
There is no assumption that a density crossing is unique. -/
noncomputable section
open Filter Topology Set HardSpheres
namespace Shock
variable {M b : ℝ} {m : ℕ → ℝ} {F : ℕ → Path} {G H : Path}


theorem LocalProfileCompactness.extract (h : LocalProfileCompactness M)
    (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n))
    (hb : Tendsto m atTop (𝓝 b)) (x : ℕ → ℝ) :
    ∃ (i : ℕ → ℕ) (H : Path), StrictMono i ∧ Entire b H ∧
      ∀ y, Tendsto (fun n => F (i n) (x (i n)+y)) atTop (𝓝 (H y)) := by
  obtain ⟨i,c,H,hi,_,hc,hL,hH⟩ := h m F x hm hf
  have he := tendsto_nhds_unique hc (hb.comp hi.tendsto_atTop)
  subst c
  exact ⟨i,H,hi,hH,fun y => hL.tendsto_comp H.continuous.continuousAt tendsto_const_nhds⟩

theorem LocalProfileCompactness.entire (h : LocalProfileCompactness M)
    (hm : b ∈ Icc 1 M) (hf : Profile b H) : Entire b H := by
  obtain ⟨i,G,_,hg,ht⟩ := h.extract (m := fun _ => b) (F := fun _ => H)
    (fun _ => hm) (fun _ => hf) tendsto_const_nhds (fun _ => 0)
  have he : G = H := BoundedContinuousFunction.ext fun y =>
    tendsto_nhds_unique (ht y) (by simp)
  exact he ▸ hg

theorem Entire.sonic_eq (h : Entire 1 G) (y : ℝ) : G y = left 1 := by
  rcases h.ends with hl|hr|⟨hs,_⟩
  · exact hl y
  · rw [hr,right_one]
  exact absurd hs (lt_irrefl _)

theorem Entire.profile_of_phase (h : Entire b G) (hb : 1 ≤ b) (hp : Phase b G) :
    Profile b G := by
  rcases hb.eq_or_lt with he|he
  · subst b
    have heq : G = sonic := BoundedContinuousFunction.ext h.sonic_eq
    rw [heq]
    exact sonic_profile
  have hc := compression_strict he
  unfold Phase at hp
  rcases h.ends with hl|hr|⟨_,hl,hr⟩
  · rw [hl,density_left] at hp
    linarith
  · rw [hr,density_right] at hp
    linarith
  exact ⟨⟨h.toEquation,hl,hr⟩,h.nonneg⟩

theorem Entire.entropy_bounds (h : Entire b G) (hp : Profile b G) (x : ℝ) :
    entropyFlux (right b) ≤ entropyFlux (G x) ∧ entropyFlux (G x) ≤ entropyFlux (left b) :=
  ⟨le_of_tendsto ((continuous_entropyFlux.tendsto _).comp hp.downstream)
      ((eventually_ge_atTop x).mono fun _ hx => h.entropy.antitone hx),
    ge_of_tendsto ((continuous_entropyFlux.tendsto _).comp hp.upstream)
      ((eventually_le_atBot x).mono fun _ hx => h.entropy.antitone hx)⟩

/-- Equality of endpoint entropy forces a constant orbit. Thus distinguishing
the two ends in this argument needs no formula for the entropy jump. -/
theorem Entire.ends_eq (h : Entire b G) (hp : Profile b G)
    (he : entropyFlux (right b) = entropyFlux (left b)) : left b = right b := by
  have hc (x : ℝ) : entropyFlux (G x) = entropyFlux (left b) :=
    le_antisymm (h.entropy_bounds hp x).2 (he ▸ (h.entropy_bounds hp x).1)
  rcases h.rigid (fun x => (hc x).trans (hc 0).symm) with hl|hr
  · exact tendsto_nhds_unique (show Tendsto G atTop (𝓝 (left b)) from
      tendsto_const_nhds.congr' (Eventually.of_forall fun x => (hl x).symm)) hp.downstream
  · exact tendsto_nhds_unique hp.upstream (show Tendsto G atBot (𝓝 (right b)) from
      tendsto_const_nhds.congr' (Eventually.of_forall fun x => (hr x).symm))

theorem squeeze_right (h : LocalProfileCompactness M)
    (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n))
    (hb : Tendsto m atTop (𝓝 b)) (hL : LocalLimit F G) (hg : Profile b G) (hG : Entire b G)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (hH : Entire b H)
    (ht : ∀ y, Tendsto (fun n => F n (x n+y)) atTop (𝓝 (H y))) :
    ∀ y, H y = right b := by
  have hE (n) := h.entire (hm n) (hf n)
  have he (y) : entropyFlux (H y) = entropyFlux (right b) := by
    have hy := (continuous_entropyFlux.tendsto _).comp (ht y)
    refine le_antisymm (le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := entropyFlux (H y)))
      ((continuous_entropyFlux.tendsto _).comp hg.downstream) ?_) ?_
    · exact Eventually.of_forall fun L => le_of_tendsto_of_tendsto hy
        ((continuous_entropyFlux.tendsto _).comp (hL.point L))
        (((tendsto_atTop_add_const_right _ y hx).eventually (eventually_ge_atTop L)).mono
          fun n hn => (hE n).entropy.antitone hn)
    · exact le_of_tendsto_of_tendsto
        (((continuous_entropyFlux.comp continuous_right).tendsto _).comp hb) hy
        (Eventually.of_forall fun n => ((hE n).entropy_bounds (hf n) _).1)
  rcases hH.rigid (fun y => (he y).trans (he 0).symm) with hl|hr
  · exact fun y => (hl y).trans (hG.ends_eq hg (by rw [← he 0,hl]))
  exact hr

theorem squeeze_left (h : LocalProfileCompactness M)
    (hm : ∀ n, m n ∈ Icc 1 M) (hf : ∀ n, Profile (m n) (F n))
    (hb : Tendsto m atTop (𝓝 b)) (hL : LocalLimit F G) (hg : Profile b G) (hG : Entire b G)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atBot) (hH : Entire b H)
    (ht : ∀ y, Tendsto (fun n => F n (x n+y)) atTop (𝓝 (H y))) :
    ∀ y, H y = left b := by
  have hE (n) := h.entire (hm n) (hf n)
  have he (y) : entropyFlux (H y) = entropyFlux (left b) := by
    have hy := (continuous_entropyFlux.tendsto _).comp (ht y)
    refine le_antisymm ?_ (le_of_tendsto_of_tendsto
      ((continuous_entropyFlux.tendsto _).comp hg.upstream)
      (tendsto_const_nhds (x := entropyFlux (H y))) ?_)
    · exact le_of_tendsto_of_tendsto hy
        (((continuous_entropyFlux.comp continuous_left).tendsto _).comp hb)
        (Eventually.of_forall fun n => ((hE n).entropy_bounds (hf n) _).2)
    · exact Eventually.of_forall fun L => le_of_tendsto_of_tendsto
        ((continuous_entropyFlux.tendsto _).comp (hL.point L)) hy
        (((tendsto_atBot_add_const_right _ y hx).eventually (eventually_le_atBot L)).mono
          fun n hn => (hE n).entropy.antitone hn)
  rcases hH.rigid (fun y => (he y).trans (he 0).symm) with hl|hr
  · exact hl
  exact fun y => (hr y).trans (hG.ends_eq hg (by rw [← he 0,hr])).symm

end Shock
