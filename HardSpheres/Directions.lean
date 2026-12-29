import HardSpheres.Geometry

/-! Coordinate vectors and normalized orthogonal directions. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HardSpheres

def axis8 (i : Fin 3) : V := EuclideanSpace.single i 1

theorem axis8_norm (i : Fin 3) : ‖axis8 i‖ = 1 := by
  simp [axis8]

theorem axis8_inner (i : Fin 3) (v : V) : ⟪axis8 i,v⟫ = v i := by
  simp [axis8,EuclideanSpace.inner_single_left]

theorem coord_bound8 (v : V) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [axis8_inner,axis8_norm] using abs_real_inner_le_norm (axis8 i) v

def direction8 (v : V) (hv : v ≠ 0) : S :=
  ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

theorem orthogonal8 {u : V} (hu : ‖u‖ = 1) :
    ∃ z : V, ‖z‖ = 1 ∧ ⟪u,z⟫ = 0 := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have ha := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
  rw [finrank_euclideanSpace_fin,finrank_span_singleton hn] at ha
  have hb : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at ha
    contradiction
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine ⟨direction8 v hv',mem_sphere_zero_iff_norm.mp (direction8 v hv').property,?_⟩
  change ⟪u,‖v‖⁻¹ • v⟫ = 0
  rw [real_inner_smul_right,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv,mul_zero]

end HardSpheres
