import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSymmetry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularWindowSymmetry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceDecay
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFrame

/-! Equivariant finite source selection for prescribed compact test lists. -/

noncomputable section

open Filter Set MeasureTheory QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock
open private spatialWindow spatialWindow_rotation spatialWindow_sign spatialWindow_mate
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularWindowSymmetry
open private fittedSourceCellSpace_closed from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection
open private fittedSourceSpace_closed fittedSourceCellSpace_le
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceSum
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private physicalMate physicalMate_apply from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V)
    (massFloor high : ℝ)

private instance (D : ℕ) : FiniteDimensional ℂ (physicalPolynomialSpan x D) :=
  physicalPolynomialSpan_finite x D

/-- A physical orthonormal basis for the finite polynomial space chosen
in each original free cell. -/
def fittedPolynomialTests (D : ℕ → ℕ) (j : ℕ) :
    Fin (Module.finrank ℂ (physicalPolynomialSpan x (D j))) → x.H.E :=
  fun a => (stdOrthonormalBasis ℂ (physicalPolynomialSpan x (D j)) a).val

variable (D : ℕ → ℕ)

/-- The spatially localized projection associated to the polynomial tests. -/
def fittedPolynomialProjection : Op x.H :=
  fittedSourceProjection F massFloor high (fittedPolynomialTests D)

private theorem localized_polynomial_mem (j : ℕ) (B : Set Space3) (hB : MeasurableSet B)
    (v : x.H.E) (hv : v ∈ physicalPolynomialSpan x (D j)) :
    spatialWindow x B (fittedSourceCut F massFloor high j v) ∈
      fittedSourceCellSpace F massFloor high j (fittedPolynomialTests D j) := by
  let H := physicalPolynomialSpan x (D j)
  let b := stdOrthonormalBasis ℂ H
  let S := fittedSourceCellSpace F massFloor high j (fittedPolynomialTests D j)
  let T := (spatialWindow x B * fittedSourceCut F massFloor high j).toLinearMap.comp H.subtype
  have h : Submodule.span ℂ (range b) ≤ S.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact fittedSourceCellSpace_window F massFloor high j (fittedPolynomialTests D j) i B hB
  rw [show Submodule.span ℂ (range b) = ⊤ from b.toBasis.span_eq] at h
  exact h (show (⟨v,hv⟩ : H) ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top)

private theorem fittedPolynomialSpace_preserves {σ : ℂ →+* ℂ} (T : x.H.E →ₛₗ[σ] x.H.E)
    (hcont : Continuous T) (hT : ∀ j w, w ∈ physicalPolynomialSpan x (D j) →
      T w ∈ physicalPolynomialSpan x (D j))
    (hcut : ∀ j w, T (fittedSourceCut F massFloor high j w) = fittedSourceCut F massFloor high j (T w))
    (hwin : ∀ B : Set Space3, MeasurableSet B → ∃ B' : Set Space3, MeasurableSet B' ∧
      ∀ w, T (spatialWindow x B w) = spatialWindow x B' (T w)) :
    ∀ w ∈ fittedSourceSpace F massFloor high (fittedPolynomialTests D),
      T w ∈ fittedSourceSpace F massFloor high (fittedPolynomialTests D) := by
  let V := fittedSourceSpace F massFloor high (fittedPolynomialTests D)
  have hcell (j : ℕ) :
      let Sj := fittedSourceCellSpace F massFloor high j (fittedPolynomialTests D j)
      Sj ≤ Sj.comap T := by
    intro Sj
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, B, hB, rfl⟩
      obtain ⟨B', hB', hEq⟩ := hwin B hB
      change T (spatialWindow x B (fittedSourceCut F massFloor high j (fittedPolynomialTests D j i))) ∈ Sj
      rw [hEq, hcut]
      exact localized_polynomial_mem F massFloor high D j B' hB' _
        (hT j _ (stdOrthonormalBasis ℂ (physicalPolynomialSpan x (D j)) i).property)
    · exact (fittedSourceCellSpace_closed F massFloor high j (fittedPolynomialTests D j)).preimage hcont
  have htop : V ≤ V.comap T := by
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro j w hw
      exact fittedSourceCellSpace_le F massFloor high (fittedPolynomialTests D) j (hcell j hw)
    · exact (fittedSourceSpace_closed F massFloor high (fittedPolynomialTests D)).preimage hcont
  exact fun w hw => htop hw

private theorem starProjection_intertwines {σ : ℂ →+* ℂ} (T : x.H.E →ₛₗ[σ] x.H.E)
    (Ti : x.H.E → x.H.E) (hTi : Function.RightInverse Ti T)
    (hinner : ∀ v w, ⟪T v, T w⟫_ℂ = σ ⟪v,w⟫_ℂ)
    (S : Submodule ℂ x.H.E) [S.HasOrthogonalProjection]
    (hT : ∀ w ∈ S, T w ∈ S) (hI : ∀ w ∈ S, Ti w ∈ S) (v : x.H.E) :
    S.starProjection (T v) = T (S.starProjection v) := by
  apply S.eq_starProjection_of_mem_of_inner_eq_zero (hT _ (S.starProjection_apply_mem v))
  intro w hw
  rw [← map_sub, ← hTi w, hinner, (Submodule.mem_orthogonal' S _).mp
    (S.sub_starProjection_mem_orthogonal v) _ (hI w hw), map_zero]

/-- The fitted polynomial source projection satisfies every spatial and
discrete symmetry of the original physical source contract. -/
theorem fittedPolynomialProjection_equivariant :
    spatiallyEquivariant x (fittedPolynomialProjection F massFloor high D) := by
  let U := fittedSourceSpace F massFloor high (fittedPolynomialTests D)
  let Q := fittedPolynomialProjection F massFloor high D
  have hcut (j : ℕ) := fittedSourceCut_equivariant F massFloor high j
  have hrot (A : Lorentz) (hA : A.L (1,0) = (1,0)) :
      ∀ w ∈ U, x.F.boost A w ∈ U := by
    apply fittedPolynomialSpace_preserves F massFloor high D (x.F.boost A).toLinearEquiv.toLinearMap
      (x.F.boost A).continuous
    · exact fun j => physicalPolynomialSpan_rotation x (D j) A hA
    · exact fun j w => (DFunLike.congr_fun ((hcut j).2.1 A hA).eq w).symm
    · intro B hB
      let R := (vacancyLorentzRotation A hA).val
      exact ⟨R.symm ⁻¹' B, R.symm.continuous.measurable hB, spatialWindow_rotation x A hA B hB⟩
  let S := x.θ.boundary.symmetry
  have hsign : ∀ w ∈ U, S.sign w ∈ U := by
    apply fittedPolynomialSpace_preserves F massFloor high D S.sign.toLinearEquiv.toLinearMap S.sign.continuous
    · exact fun j => physicalPolynomialSpan_sign x (D j)
    · exact fun j w => (DFunLike.congr_fun (hcut j).2.2.1.eq w).symm
    · exact fun B hB => ⟨B,hB,spatialWindow_sign x B hB⟩
  have hmate : ∀ w ∈ U, S.mate w ∈ U := by
    have h := fittedPolynomialSpace_preserves F massFloor high D (physicalMate x).toLinearEquiv.toLinearMap
      (physicalMate x).continuous
    simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, physicalMate_apply] at h
    apply h
    · exact fun j => physicalPolynomialSpan_mate x (D j)
    · exact fun j w => ((hcut j).2.2.2 w).symm
    · exact fun B hB => ⟨(Neg.neg : Space3 → Space3) ⁻¹' B, measurable_neg hB, spatialWindow_mate x B hB⟩
  refine ⟨fittedSourceProjection_commutes_spatial F massFloor high (fittedPolynomialTests D), ?_, ?_, ?_⟩
  · intro A hA
    apply ContinuousLinearMap.ext
    intro v
    let T := x.F.boost A
    exact starProjection_intertwines T.toLinearEquiv.toLinearMap T.symm T.apply_symm_apply
      T.inner_map_map U (hrot A hA)
      (fun w hw => by rw [inverse_boost]; exact hrot _ (vacancyInverse_rest A hA) _ hw) v
  · apply ContinuousLinearMap.ext
    intro v
    exact starProjection_intertwines S.sign.toLinearEquiv.toLinearMap S.sign (RowSign.involutive S)
      S.sign.inner_map_map U hsign hsign v
  · intro v
    let T := physicalMate x
    have happly (w : x.H.E) : T w = S.mate w := physicalMate_apply x w
    have hTi : Function.RightInverse S.mate T := fun w => by
      rw [happly, S.involutive]
    have hinner (u w : x.H.E) : ⟪T u, T w⟫_ℂ = conj ⟪u, w⟫_ℂ := by
      simp only [happly, S.anti]
    have hTU (w : x.H.E) (hw : w ∈ U) : T w ∈ U := by
      rw [happly]
      exact hmate w hw
    have h := starProjection_intertwines T.toLinearEquiv.toLinearMap S.mate hTi
      hinner U hTU hmate v
    change U.starProjection (T v) = T (U.starProjection v) at h
    rw [happly, happly] at h
    exact h

private theorem polynomial_approx_of_near (j : ℕ) (u w : x.H.E)
    (hw : w ∈ physicalPolynomialSpan x (D j)) :
    ‖fittedSourceCut F massFloor high j u -
        cellProjection x M j (fittedPolynomialProjection F massFloor high D u)‖ ≤ ‖u - w‖ := by
  let tests := fittedPolynomialTests (x := x) D
  let U := fittedSourceCellSpace F massFloor high j (tests j)
  let Q := fittedSourceCellProjection F massFloor high j (tests j)
  let K := fittedSourceCut F massFloor high j
  have hcell := DFunLike.congr_fun (fittedSourceProjection_cell F massFloor high tests j).1 u
  have hQK := congrArg star (fittedSourceCellProjection_cut F massFloor high j (tests j))
  rw [star_mul, (fittedSourceCut_projection F massFloor high j).1.star_eq,
    (fittedSourceCellProjection_isProjection F massFloor high j (tests j)).1.star_eq] at hQK
  have hKw : K w ∈ U := by
    have h := localized_polynomial_mem F massFloor high D j univ MeasurableSet.univ w hw
    simpa only [spatialWindow, preimage_univ, x.F.charge.unit, one_apply_eq_self] using h
  have hk : ‖K‖ ≤ 1 := IsStarProjection.norm_le _ ⟨(fittedSourceCut_projection F massFloor high j).2,
    (fittedSourceCut_projection F massFloor high j).1⟩
  change ‖K u - (cellProjection x M j * fittedSourceProjection F massFloor high tests) u‖ ≤ _
  rw [hcell, ← show Q (K u) = Q u from DFunLike.congr_fun hQK u, ← dist_eq_norm]
  change dist (K u) (U.starProjection (K u)) ≤ _
  rw [U.dist_starProjection_eq_infDist]
  refine (Metric.infDist_le_dist_of_mem hKw).trans ?_
  rw [dist_eq_norm, ← map_sub]
  calc
    ‖K (u - w)‖ ≤ ‖K‖ * ‖u - w‖ := K.le_opNorm _
    _ ≤ 1 * ‖u - w‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = ‖u - w‖ := one_mul _

/-- Given compact physical lists and positive tolerances in every cell,
choose one equivariant projection approximating all exact fitted cuts.
Its literal Cartesian frame and both strong signed free limits use the
same projection and the same finite tests. -/
theorem exists_fittedPolynomialProjection (habove : M.B ≤ high)
    (L : ℕ → Set x.H.E) (hL : ∀ j, IsCompact (L j)) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ D : ℕ → ℕ,
      let Qa := fittedPolynomialProjection F massFloor high D
      spatiallyEquivariant x Qa ∧
      (∀ j u, u ∈ L j → ‖fittedSourceCut F massFloor high j u -
        cellProjection x M j (Qa u)‖ < ε j) ∧
      (fittedSourceFrame F massFloor high (fittedPolynomialTests D)).projects x Qa ∧
      decaysOnFree x Qa := by
  choose D hD using fun j => exists_physicalPolynomialSpan_approx x (L j) (hL j) (hε j)
  refine ⟨D, fittedPolynomialProjection_equivariant F massFloor high D, ?_,
    fittedSourceFrame_projects F massFloor high (fittedPolynomialTests D),
    fittedSourceProjection_decays F massFloor high habove (fittedPolynomialTests D)⟩
  intro j u hu
  obtain ⟨w, hw, he⟩ := hD j u hu
  exact (polynomial_approx_of_near F massFloor high D j u w hw).trans_lt he

end QG.Scalar.Scattering.AnnularFrame
