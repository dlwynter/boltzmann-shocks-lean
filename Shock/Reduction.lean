import Shock.Ascoli

/-! The reduced square in the topology of uniform convergence on
compact spatial intervals, with values in the full velocity Banach space. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


def CompactRestrictions (P : Op) :=
  ∀ (K : Set ℝ), IsCompact K → ∀ S : Set Path, Bornology.IsBounded S →
    IsCompact (closure ((fun f => (P f).domRestrict K) '' S))

theorem LocallyCompactOp.restrictions {P : Op} (h : LocallyCompactOp P) :
    CompactRestrictions P := by
  intro K hk S hs
  obtain ⟨B,hB⟩ := hs.exists_norm_le
  rw [isCompact_iff_isSeqCompact]
  intro g hg
  have ht (n : ℕ) : ∃ f ∈ S, dist ((P f).domRestrict K) (g n) < 1 / ((n:ℝ)+1) := by
    obtain ⟨_,⟨f,hf,rfl⟩,he⟩ := Metric.mem_closure_iff.mp (hg n)
      (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨f,hf,(dist_comm _ _).trans_lt he⟩
  choose f hf he using ht
  obtain ⟨i,F,hi,hu⟩ := h f B (fun n => hB _ (hf n))
  have hl : Tendsto (fun n => (P (f (i n))).domRestrict K) atTop (𝓝 (F.domRestrict K)) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
        (tendstoLocallyUniformly_iff_forall_isCompact.mp hu K hk))
  refine ⟨_,isClosed_closure.mem_of_tendsto hl
    (Eventually.of_forall fun n => subset_closure (mem_image_of_mem _ (hf (i n)))),i,hi,?_⟩
  exact hl.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (he (i n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hi.tendsto_atTop))

/-- N here takes values in the normalized source coordinates. The full
transport term is T * N. Both factors in the reduction act on Path. -/
def ReducedCompactness (A : Path) (R : Correction) :=
  ∃ (T N : Op) (r : ℝ) (X : Op), Solves (rateCoeff A) T ∧ Represents A R N ∧
    0 < r ∧ Multiplies (fun _ => radialCut r) X ∧
    let H := T*(1-X)*N
    let U := T*X*N
    LocalOperator H ∧ LocalOperator U ∧ LocallyCompactOp (N*U) ∧
    ‖H‖ ≤ 31/32 ∧ ∃ h : ‖H‖ < 1,
      let D := resolvent H h * U
      (1-H)*(1-D) = 1-T*N ∧ LocalOperator D ∧
      LocallyCompactOp (D^2) ∧ CompactRestrictions (D^2)

theorem reduced_compactness {A : Path} {R : Correction} {c : ℝ}
    (ha : Nonnegative A) (hk : IsCompact (closure (range A)))
    (hp : 0 < c) (hf : ∀ x v, c*bracket v ≤ frequency8 (phys (A x)) v)
    (hr : Collective R) : ReducedCompactness A R := by
  obtain ⟨L,hd⟩ := damping_exists hp hf
  obtain ⟨T,ht⟩ := hd.solve
  obtain ⟨N,hn,hl⟩ := hr.realize A
  obtain ⟨r,hp',hc⟩ := high_contraction hn hr ha hk hd ht
  obtain ⟨X,hx,hl'⟩ := radialCut_op r
  let H := T*(1-X)*N
  let U := T*X*N
  have hh : LocalOperator H := (ht.localOp.mul (local_id.sub hl')).mul hl
  have hu : LocalOperator U := (ht.localOp.mul hl').mul hl
  have hi : LocallyCompactOp (N*U) := compact_intermediate hk hr hn hd ht hp' hx
  have h : ‖H‖ < 1 := (hc X hx).trans_lt (by norm_num)
  have h₁ : LocallyCompactOp (U*U) := by
    change LocallyCompactOp (T*X*N*U)
    rw [mul_assoc]; exact hi.left (ht.localOp.mul hl')
  have h₂ : LocallyCompactOp (H*U) := by
    change LocallyCompactOp (T*(1-X)*N*U)
    rw [mul_assoc]; exact hi.left (ht.localOp.mul (local_id.sub hl'))
  have he : H+U = T*N := by
    unfold H U; rw [← add_mul,← mul_add,sub_add_cancel,mul_one]
  obtain ⟨hf',hd'⟩ := reduced_square h hh hu h₁ h₂
  rw [he] at hf'
  exact ⟨T,N,r,X,ht,hn,hp',hx,hh,hu,hi,hc _ hx,h,hf',(hh.resolvent h).mul hu,hd',hd'.restrictions⟩

/-- Section 14 with any finite number of correcting columns and functionals. -/
theorem local_compactness_reduced_square {A : Path} {c : ℝ} (ha : Nonnegative A)
    (hk : WithEnds A) (hp : 0 < c)
    (hf : ∀ x v, c*bracket v ≤ frequency8 (phys (A x)) v)
    {n : ℕ} {d : Fin n → ℝ → Shock.Z} {l : Fin n → ℝ → Functional}
    (hd : ∀ j, WithEnds (d j)) (hl : ∀ j, WithEnds (l j)) :
    ReducedCompactness A (finiteCorrection d l) :=
  reduced_compactness ha hk.compact hp hf (collective_finite hd hl)
end Shock

