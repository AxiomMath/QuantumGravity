import QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorWeight

/-! The tensor daughter's three-scalar path on the completed carrier,
including the annular comoving weight. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private tensorIncident_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorInsertion
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarVertexConstant tensorScalarVertexConstant_nonneg tensorScalarVertex_measurable
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private ae_symmetrize_congr liftScalarOccupation scalarOccupationOrdered scalarTripleSpin
  tripleSplit_preserving tripleSplit_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private tripleSplit from QG.Scalar.Fields.Occupation.TripleFibre

private abbrev spectator : Measure Unit := Measure.dirac ()

private theorem unitIncident_preserving :
    MeasurePreserving (fun k : Space3 => (k, ())) volume (incidentMeasure spectator) := by
  refine ⟨measurable_id.prodMk measurable_const, ?_⟩
  exact (Measure.prod_dirac ()).symm

private theorem unitIncident_fst_preserving :
    MeasurePreserving (Prod.fst : Space3 × Unit → Space3) (incidentMeasure spectator) volume := by
  rw [incidentMeasure, Measure.prod_dirac]
  refine ⟨measurable_fst, ?_⟩
  rw [Measure.map_map measurable_fst unitIncident_preserving.measurable]
  exact Measure.map_id

private def attachUnit (k : Shell 3) : SplitPlane × (Space3 × Unit) :=
  (tripleSplit k |>.1, (tripleSplit k |>.2, ()))

private theorem attachUnit_preserving :
    MeasurePreserving attachUnit volume (splitMeasure (incidentMeasure spectator)) :=
  ((MeasurePreserving.id (volume : Measure SplitPlane)).prod unitIncident_preserving).comp
    tripleSplit_preserving

private theorem attachUnit_apply (k : Shell 3) : attachUnit k = ((k 0, k 1), (k 2, ())) := rfl

private def tensorScalarDescendantFactor : ℂ := (2 * Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)

private def scalarDescendantWave (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ)
    (f : Space3 → ℂ) (k : Shell 3) (s : Spins 3) : ℂ :=
  if s = scalarTripleSpin then
    tensorScalarDescendantFactor * ∑ i : Axis, ∑ j : Axis,
      rareReturn_gapVertexCoefficient cut D b (rareReturn_tensorScalarVertex c i j) (k 0, k 1) *
        (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) * f (k 0+k 1+k 2))
  else 0

private def scalarDescendantWeight (c : Constants) (L p : ℝ) (k : Shell 3) : ℂ :=
  (((1 + L * c.hbar * (∑ j, ‖k j‖)) ^ p : ℝ) : ℂ)

private theorem scalarDescendantWeight_symm (c : Constants) (L p : ℝ) (k : Shell 3)
    (σ : Equiv.Perm (Fin 3)) : scalarDescendantWeight c L p (k ∘ σ) =
      scalarDescendantWeight c L p k := by
  unfold scalarDescendantWeight
  rw [show (∑ j, ‖(k ∘ σ) j‖) = ∑ j, ‖k j‖ from Equiv.sum_comp σ (fun j => ‖k j‖)]

private theorem scalarDescendantWeight_symmetrize (c : Constants) (L p : ℝ)
    (F : Sector 3) (k : Shell 3) (s : Spins 3) :
    symmetrize (fun q a => scalarDescendantWeight c L p q * F q a) k s =
      scalarDescendantWeight c L p k * symmetrize F k s := by
  simp only [symmetrize, scalarDescendantWeight_symm, ← Finset.mul_sum, mul_div_assoc]

/-- Two ordered dyads acting first on the incident scalar and then on
its tensor daughter give a pure three-scalar column. The annular
bound uses the actual completed-carrier norm after weighting and
symmetrization, with the finite spin sum explicit. -/
theorem rareReturn_tensorScalarDescendant_weighted (c : Constants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : Hilbert} (S : Sectors H) (cut : ShearCut) (D : RareGapCut)
      (a b : ℕ) {L R p : ℝ}, 0 < L → 0 < R → 0 ≤ p →
      ∀ f : Lp ℂ 2 (volume : Measure Space3),
      (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      let B := 4 * c.hbar * R * w * (1+8*v)
      let C := tensorScalarVertexConstant c
      ∃ y : H.E,
        S.wave 3 y =ᵐ[volume] (fun k s => scalarDescendantWeight c L p k *
          symmetrize (scalarDescendantWave c cut D a b f) k s) ∧
        (∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) ∧
        ‖y‖ ≤ ‖tensorScalarDescendantFactor‖ * 9 *
          ((1+B)^p * Real.sqrt (A * C^2 * R^4 * w^9 * v^5 / L^4) * ‖f‖) := by
  obtain ⟨A, hA, hAnnular⟩ := rareReturn_gapTensorTwoBlock_annular c
  refine ⟨A, hA, ?_⟩
  intro H S cut D a b L R p hL hR hp f hf w v B C
  let fp := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
  let V := rareReturn_tensorScalarVertex c
  have hf' : ∀ᵐ x ∂incidentMeasure spectator, fp x ≠ 0 → ‖x.1‖ ≤ R/L := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving,
      unitIncident_fst_preserving.quasiMeasurePreserving.ae hf] with x hx h
    change fp x = f x.1 at hx
    rwa [hx]
  let K := A * C^2 * R^4 * w^9 * v^5 / L^4
  have hw : 0 < w := gapWidth_pos _ _
  have hv : 0 < v := gapWidth_pos _ _
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  let P (i j : Axis) := rareReturn_gapTensorTwoBlock spectator c cut D a b i j (V i j)
    (tensorScalarVertex_measurable c i j) C (tensorScalarVertexConstant_nonneg c)
    (rareReturn_tensorScalarVertex_bound c cut D b i j) fp
  have hP (i j : Axis) : ‖P i j‖ ≤ Real.sqrt K * ‖f‖ := by
    have h := hAnnular spectator cut D a b i j (V i j) (tensorScalarVertex_measurable c i j) C
      (tensorScalarVertexConstant_nonneg c) (rareReturn_tensorScalarVertex_bound c cut D b i j)
      hL hR fp hf'
    change ‖P i j‖^2 ≤ K * ‖fp‖^2 at h
    have hfp : ‖fp‖ = ‖f‖ := LinearIsometry.norm_map _ _
    rw [hfp, ← Real.sq_sqrt hK, ← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h
  have hW (i j : Axis) := rareReturn_gapTensorTwoBlock_weighted spectator c cut D a b i j (V i j)
    (tensorScalarVertex_measurable c i j) C (tensorScalarVertexConstant_nonneg c)
    (rareReturn_tensorScalarVertex_bound c cut D b i j) hL hR hp fp hf'
  choose U hU hUnorm using hW
  let G (i j : Axis) : SpinWave 3 := Lp.compMeasurePreservingₗᵢ ℂ attachUnit attachUnit_preserving (U i j)
  let g : SpinWave 3 := tensorScalarDescendantFactor • ∑ i : Axis, ∑ j : Axis, G i j
  have hG (i j : Axis) : G i j =ᵐ[volume] fun k =>
      scalarDescendantWeight c L p k *
        (rareReturn_gapVertexCoefficient cut D b (V i j) (k 0,k 1) *
          (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) * f (k 0+k 1+k 2))) := by
    have hcomp := Lp.coeFn_compMeasurePreserving (U i j) attachUnit_preserving
    have hPae := rareReturn_gapTensorTwoBlock_ae spectator c cut D a b i j (V i j)
      (tensorScalarVertex_measurable c i j) C (tensorScalarVertexConstant_nonneg c)
      (rareReturn_tensorScalarVertex_bound c cut D b i j) fp
    have hinput := Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving
    have hsource := (splitIncident_quasiPreserving spectator).comp
      ((tensorIncident_preserving spectator).quasiMeasurePreserving.comp
        (splitIncident_quasiPreserving (incidentMeasure spectator)))
    have ha := attachUnit_preserving.quasiMeasurePreserving
    filter_upwards [hcomp, ha.ae_eq_comp (hU i j), ha.ae_eq_comp hPae,
      (hsource.comp ha).ae_eq_comp hinput] with k hk hU hP hinput
    change Lp.compMeasurePreserving attachUnit attachUnit_preserving (U i j) k = _
    rw [hk]
    change U i j (attachUnit k) = _
    change U i j (attachUnit k) = _ * P i j (attachUnit k) at hU
    change P i j (attachUnit k) = _ at hP
    rw [hU, hP]
    change fp (k 0+k 1+k 2, ()) = f (k 0+k 1+k 2) at hinput
    rw [scalarDescendantWeight, Fin.sum_univ_three]
    simp only [Function.comp_apply, attachUnit_apply, hinput]
  have hg : g =ᵐ[volume] fun k =>
      scalarDescendantWeight c L p k * (scalarDescendantWave c cut D a b f k scalarTripleSpin) := by
    have hsum := ae_all_iff.mpr (fun i : Axis => Lp.coeFn_finsetSum Finset.univ (G i))
    have hG' := ae_all_iff.mpr fun i : Axis => ae_all_iff.mpr (hG i)
    filter_upwards [Lp.coeFn_smul tensorScalarDescendantFactor (∑ i, ∑ j, G i j),
      Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, G i j), hsum, hG'] with k h₁ h₂ h₃ h₄
    change (tensorScalarDescendantFactor • ∑ i, ∑ j, G i j : SpinWave 3) k = _
    rw [h₁, Pi.smul_apply, h₂, Finset.sum_apply, smul_eq_mul]
    simp only [h₃, Finset.sum_apply, h₄, scalarDescendantWave, ite_true, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  obtain ⟨y, hy, hz, hn⟩ := liftScalarOccupation S g
  refine ⟨y, hy.trans ?_, hz, hn.trans ?_⟩
  · refine (ae_symmetrize_congr ?_).trans (ae_of_all _ fun k => funext
      (scalarDescendantWeight_symmetrize c L p (scalarDescendantWave c cut D a b f) k))
    filter_upwards [hg, Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk hzero
    funext s
    by_cases hs : s = scalarTripleSpin
    · subst s
      simpa only [scalarOccupationOrdered, ite_true] using hk
    · simp only [scalarOccupationOrdered, scalarDescendantWave, hs, ite_false, hzero,
        Pi.zero_apply, mul_zero]
  · have hGnorm (i j : Axis) : ‖G i j‖ ≤ (1+B)^p * Real.sqrt K * ‖f‖ := by
      dsimp only [G]
      rw [LinearIsometry.norm_map, mul_assoc]
      exact (hUnorm i j).trans (mul_le_mul_of_nonneg_left (hP i j) (Real.rpow_nonneg (by
        positivity [c.quantum]) _))
    dsimp only [g]
    rw [norm_smul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simp_rw [show (9 : ℝ) = ∑ _i : Axis, ∑ _j : Axis, (1 : ℝ) by norm_num]
    simp only [Finset.sum_mul, one_mul]
    exact Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hGnorm i j)

end QG.Scalar.Fields
