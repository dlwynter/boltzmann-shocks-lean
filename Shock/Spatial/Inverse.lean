import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The split Fredholm operator and smooth curve criterion from the supplied
`ShockSpatial.lean`. Neither the kernel dimension nor a phase border is prescribed. -/

noncomputable section
open Filter Topology Set
open scoped ContDiff

namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace X]

/-- If a smooth, locally invertible change of variable turns the curve
into one with a smooth prescribed derivative in terms of the curve, then
the curve itself is smooth near the base point, to each finite order. -/
theorem smooth_curve (u : ℝ → X) (hc : Continuous u)
    (N P : X → X) (hN : ContDiff ℝ ∞ N) (hP : ContDiff ℝ ∞ P)
    (hd : HasFDerivAt N (ContinuousLinearMap.id ℝ X) (u 0))
    (he : ∀ t, HasDerivAt (N ∘ u) (P (u t)) t) :
    ContDiffAt ℝ ∞ u 0 := by
  let e := ContinuousLinearEquiv.refl ℝ X
  have hd' : HasFDerivAt N (e : X →L[ℝ] X) (u 0) := hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hh := hN.contDiffAt (x := u 0)
  let d := hh.toOpenPartialHomeomorph N hd' hn
  have hs : u 0 ∈ d.source := hh.mem_toOpenPartialHomeomorph_source hd' hn
  have hi : ContDiffAt ℝ ∞ d.symm (N (u 0)) := hh.to_localInverse hd' hn
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨univ, univ_mem, hc.continuousOn⟩
  | succ n ih =>
    have ht : ContDiffAt ℝ (↑n+1) (N ∘ u) 0 := by
      apply contDiffAt_succ_iff_hasFDerivAt.mpr
      refine ⟨fun t => ContinuousLinearMap.toSpanSingleton ℝ (P (u t)),
        ⟨univ, univ_mem, fun t _ => (he t).hasFDerivAt⟩, ?_⟩
      let S := ContinuousLinearMap.smulRightL ℝ ℝ X (ContinuousLinearMap.id ℝ ℝ)
      exact S.contDiff.contDiffAt.comp 0 ((contDiffAt_infty.mp hP.contDiffAt n).comp 0 ih)
    rw [Nat.cast_succ]
    have hinv := contDiffAt_infty.mp hi (n+1)
    rw [Nat.cast_succ] at hinv
    apply (hinv.comp 0 ht).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (d.open_source.mem_nhds hs)] with t h
    exact (d.left_inv h).symm

omit [CompleteSpace X] in
/-- Recover the graph variable from its two images by bounded linear maps.
Only injectivity on the finite dimensional kernel is used. -/
theorem split (B : X →L[ℝ] Y) (A : X →L[ℝ] Z)
    (hB : B.IsFredholm) (hA : Function.Injective A) :
    ∃ (H : Y →L[ℝ] X) (K : Z →L[ℝ] X), ∀ v, H (B v) + K (A v) = v := by
  obtain ⟨p⟩ := hB.nonempty_fredholmPackage
  let S := p.quasiInverse
  have hS (v : X) : B (S (B v)) = B v := by
    simp [S,ContinuousLinearMap.FredholmPackage.quasiInverse,p.eq_equiv]
    exact Submodule.projectionOnto_apply_left p.decDom.isTopCompl.isCompl (p.decDom.proj v)
  let T := A.domRestrict B.ker
  let : FiniteDimensional ℝ B.ker := hB.finite_ker
  let : CompleteSpace B.ker := FiniteDimensional.complete ℝ B.ker
  let : FiniteDimensional ℝ T.range := LinearMap.finiteDimensional_range T.toLinearMap
  let : CompleteSpace T.range := FiniteDimensional.complete ℝ T.range
  obtain ⟨π,hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional T.range
  let e : B.ker ≃L[ℝ] T.range :=
    ContinuousLinearEquiv.ofBijective T.rangeRestrict
      (LinearMap.ker_eq_bot.mpr (fun x y h => Subtype.ext (hA (congrArg Subtype.val h))))
      (LinearMap.range_eq_top.mpr (by rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩))
  let K := B.ker.subtypeL.comp (e.symm.toContinuousLinearMap.comp π)
  have hK (v : X) (hv : v ∈ B.ker) : K (A v) = v := by
    let u : B.ker := ⟨v,hv⟩
    change (e.symm (π (e u)) : X) = u
    rw [hπ,e.symm_apply_apply]
  refine ⟨S - K.comp (A.comp S),K,fun v => ?_⟩
  have h := hK (v - S (B v)) (by change B _ = 0; rw [map_sub,hS,sub_self])
  rw [map_sub,map_sub] at h
  change S (B v) - K (A (S (B v))) + K (A v) = v
  rw [sub_add_eq_add_sub,add_sub_assoc,h]
  abel

/-- Criterion for a weighted translation difference to be smooth at zero.
Here B is the unbordered linearization, A is multiplication by the
normal velocity, D is multiplication by the logarithmic derivative of
the weight, and Q is the quadratic term with the reciprocal weight. -/
theorem smooth_shift (B A : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (hB : B.IsFredholm) (hA : Function.Injective A)
    (Q : X →L[ℝ] X →L[ℝ] Y) (P : X → Y) (hP : ContDiff ℝ ∞ P)
    (u : ℝ → X) (hc : Continuous u) (hu : u 0 = 0)
    (hb : ∀ t, B (u t) = Q (u t) (u t) + D (A (u t)))
    (ha : ∀ t, HasDerivAt (A ∘ u) (P (u t)) t) :
    ContDiffAt ℝ ∞ u 0 := by
  obtain ⟨H,K,hs⟩ := split B A hB hA
  let N := fun v => v - H (Q v v)
  let R := K + H.comp D
  have hN : ContDiff ℝ ∞ N :=
    contDiff_id.sub (H.contDiff.comp (Q.contDiff.clm_apply contDiff_id))
  have hd : HasFDerivAt N (ContinuousLinearMap.id ℝ X) (u 0) := by
    rw [hu]
    have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : X)
    have hq : HasFDerivAt (fun v => Q v v) (0 : X →L[ℝ] Y) 0 := by
      simpa using (Q.hasFDerivAt (x := (0:X))).clm_apply hi
    simpa [N, Function.comp_def] using! hi.sub (H.hasFDerivAt.comp 0 hq)
  have he : N ∘ u = R ∘ (A ∘ u) := by
    ext t
    have h := hs (u t)
    rw [hb,map_add] at h
    change u t - H (Q (u t) (u t)) = K (A (u t)) + H (D (A (u t)))
    exact sub_eq_iff_eq_add.mpr (h.symm.trans (by abel))
  refine smooth_curve u hc N (R ∘ P) hN (R.contDiff.comp hP) hd ?_
  intro t
  rw [he]
  exact R.hasFDerivAt.comp_hasDerivAt t (ha t)

end SpatialRegularity
end
