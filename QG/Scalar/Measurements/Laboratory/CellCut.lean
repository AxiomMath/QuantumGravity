import QG.Scalar.Measurements.Laboratory.CompressedSpectrum
import QG.Scalar.Measurements.Laboratory.CellPlan
import QG.Scalar.Measurements.Laboratory.CellComparison

/-! Decompose each announced projection into the spectral cells of
its own clock. These are disjoint subprojections of that projection. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.Request

open ScalarModel Recognition Canonical.RadialDelay
open QG.Scalar.Binding.BoundedBlockSpectrum
open private sum_cells from QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperGraph

set_option autoImplicit false

variable {H : Hilbert} {j : ℕ} (R : Request H j) {P : Op H}
  (hp : IsStarProjection P) (M : UpperMesh)

def clockSpectrum : Spectrum H :=
  boundedSpectrum (Lab.compressed j P R.kernel) (compressed_sa hp R.bounded)

def piece (l : ℕ) : Op H :=
  (R.clockSpectrum hp).P (M.cell l) * P

theorem piece_below (l : ℕ) : (R.piece hp M l).range ≤ P.range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨(R.clockSpectrum hp).P (M.cell l) v,
    DFunLike.congr_fun ((compressed_tests hp R.bounded).2.2 (M.cell l) measurableSet_Ico).eq.symm v⟩

theorem piece_projection (l : ℕ) : IsStarProjection (R.piece hp M l) := by
  have hc : Commute ((R.clockSpectrum hp).P (M.cell l)) P :=
    (compressed_tests hp R.bounded).2.2 _ measurableSet_Ico
  have hC : IsStarProjection ((R.clockSpectrum hp).P (M.cell l)) := by
    refine ⟨?_,(R.clockSpectrum hp).symm _ measurableSet_Ico⟩
    change _ * _ = _
    rw [← (R.clockSpectrum hp).inter (M.cell l) (M.cell l) measurableSet_Ico measurableSet_Ico, inter_self]
  refine ⟨?_,?_⟩
  · change R.piece hp M l * R.piece hp M l = R.piece hp M l
    unfold piece
    rw [mul_assoc, ← mul_assoc P, ← hc.eq, mul_assoc _ P, hp.isIdempotentElem.eq,
      ← mul_assoc, hC.isIdempotentElem.eq]
  · change star (R.piece hp M l) = _
    unfold piece
    rw [star_mul, hp.isSelfAdjoint.star_eq, hC.isSelfAdjoint.star_eq, hc.eq]

theorem piece_inner {l k : ℕ} (hne : l ≠ k) {u v : H.E}
    (hu : u ∈ (R.piece hp M l).range) (hv : v ∈ (R.piece hp M k).range) :
    ⟪u,v⟫_ℂ = 0 := by
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨z,rfl⟩ := hv
  let A := R.clockSpectrum hp
  have hEmpty : M.cell l ∩ M.cell k = ∅ :=
    disjoint_iff_inter_eq_empty.mp (QG.Scalar.Binding.BindingUpper.disjoint M hne)
  have hZero : A.P (M.cell l) (A.P (M.cell k) (P z)) = 0 := by
    change (A.P (M.cell l) * A.P (M.cell k)) (P z) = 0
    rw [← A.inter (M.cell l) (M.cell k) measurableSet_Ico measurableSet_Ico, hEmpty]
    exact (lawZero A MeasurableSet.empty (P z)).mp measure_empty
  change ⟪A.P (M.cell l) (P w), A.P (M.cell k) (P z)⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, (A.symm (M.cell l) measurableSet_Ico).adjoint_eq,
    hZero, inner_zero_right]

theorem sum_pieces (s : Bins M j) (v : H.E) :
    ∑ l ∈ s.cells, R.piece hp M l v = P v := by
  apply sum_cells M (R.clockSpectrum hp) s.cells measurableSet_Icc s.cover
  have h : (R.clockSpectrum hp).P (Icc (baseMass j - 1) (baseMass j + 1)) = 1 :=
    (compressed_tests hp R.bounded).2.1
  rw [h, one_apply_eq_self]

end QG.Scalar.Measurements.Laboratory.Request
