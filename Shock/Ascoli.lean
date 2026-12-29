import Shock.EquiSource

/-! Local compactness of N U before a second flight. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


variable {A : Path} {R : Correction} {N : Op} {F : ℕ → Path} {B D S : ℝ}

theorem Represents.physical_sum (hn : Represents A R N) (f x v) :
    phys (N f x) v = phys (normalize (linearSource (A x) (f x))) v +
      phys (normalize (R x (advect (f x)))) v := by
  rw [hn]
  exact add_div _ _ _

theorem Intermediate.tends (h : Intermediate F B D S) (hr : Collective R)
    (hn : Represents A R N) {ι : Type} {l : Filter ι} {X : ι → ℝ} {V' : ι → V}
    {x : ℝ} {v : V} (hx : Tendsto X l (𝓝 x)) (hv : Tendsto V' l (𝓝 v)) (j : ι → ℕ) :
    Tendsto (fun i => phys (N (F (j i)) (X i)) (V' i) - phys (N (F (j i)) x) v)
      l (𝓝 0) := by
  let H (i) := F (j i) (X i)
  let K (i) := F (j i) x
  have hh (i) : ‖H i‖ ≤ B := h.norm _ _
  have hu (i) : ‖K i‖ ≤ B := h.norm _ _
  have h₁ : Tendsto (fun i => size (H i-K i)) l (𝓝 0) := by
    refine squeeze_zero (fun _ => size_nn _) (fun i =>
      advect_size (h.bound (j i)) (h.inc _) (X i) x) ?_
    simpa using (((hx.sub_const x).abs.sqrt).const_mul (Real.sqrt (((2*B)^2+D^2)*Real.pi^3)))
  have h₂ : Tendsto (fun i => ‖advect (H i-K i)‖) l (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => h.inc (j i) (X i) x) ?_
    simpa using ((hx.sub_const x).abs.const_mul D)
  have ht := (linear_tends (A.continuous.continuousAt.tendsto.comp hx) hv hh hu h.nn h₁).add
    (correction_tends hr hx hv hh hu h₂)
  rw [add_zero] at ht
  simp_rw [hn.physical_sum]
  exact ht.congr' (Eventually.of_forall fun i => by dsimp [H,K]; abel)

theorem Intermediate.equi (h : Intermediate F B D S) (hr : Collective R)
    (hn : Represents A R N) : Equicontinuous (fun n => ⇑(fields (N (F n)))) := by
  intro p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε he
  let l : Filter ((ℝ × V) × ℕ) := 𝓝 p ×ˢ ⊤
  have hp : Tendsto Prod.fst l (𝓝 p) := tendsto_fst
  have ht := h.tends hr hn ((continuous_fst.tendsto p).comp hp)
    ((continuous_snd.tendsto p).comp hp) Prod.snd
  obtain ⟨P,hP,Q,hQ,hq⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht _ he)
  have hu : ∀ n, Q n := eventually_top.mp hQ
  filter_upwards [hP] with q hq' n
  have hu' := hq hq' (hu n)
  rw [dist_zero_right,Real.norm_eq_abs] at hu'
  rw [dist_comm,Real.dist_eq]
  exact hu'

theorem Intermediate.extract (h : Intermediate F B D S)
    (ha : IsCompact (closure (range A))) (hr : Collective R) (hn : Represents A R N) :
    ∃ (i : ℕ → ℕ) (G : Path), StrictMono i ∧ LocalLimit (fun n => N (F (i n))) G := by
  have hu (n x v) := (evalW_bound (N (F n)) x v).trans (op_bound N h.bound n)
  have hb (n x v) : |phys (N (F n) x) v| ≤ ‖N‖*B :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_W v)).trans ((weighted_abs _ _).trans_le (hu n x v))
  obtain ⟨i,g,hi,hg⟩ := fields_subseq (fun n => N (F n)) hb (h.equi hr hn)
  have ht : Tight (fun n => N (F (i n))) := by
    intro ε he
    obtain ⟨r,hr'⟩ := h.tight ha hr hn ε he
    exact ⟨r,fun n => hr' (i n)⟩
  obtain ⟨G,hG⟩ := ht.upgrade hg (mul_nonneg (norm_nonneg N) h.nn) (fun n => hu (i n))
  exact ⟨i,G,hi,hG⟩

theorem compact_intermediate {c L r : ℝ} {T X : Op} (ha : IsCompact (closure (range A)))
    (hr : Collective R) (hn : Represents A R N)
    (hd : Damping (rateCoeff A) c L) (ht : Solves (rateCoeff A) T)
    (hp : 0 < r) (hx : Multiplies (fun _ => radialCut r) X) :
    LocallyCompactOp (N*(T*X*N)) := by
  intro f P hf
  obtain ⟨_,_,_,h⟩ := intermediate_exists N hd ht hp hx hf
  exact h.extract ha hr hn

end Shock

