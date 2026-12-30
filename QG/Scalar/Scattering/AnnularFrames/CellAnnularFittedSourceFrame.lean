import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceSum

/-! The literal Cartesian-wave columns of the fitted source projection. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock
open BindingSourceBundle (InternalFibre MomentumBundle)
open private pointColumns pointColumns_spec maskFixed_support withoutVacuum withoutVacuum_wave
  internalInner_trialNormalization trialNormalization_ne_zero PointColumns.rank PointColumns.vector
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
open private internalInner_eq hilbertRep_squareIntegrable hilbertColumn_sum_ae
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalColumnSource
open private trialNormalization from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private fittedSourceCellTrial fittedSourceCellProjection_vacuum
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (R : Fit d V)
    (massFloor high : ℝ) {l : ℕ → ℕ} (v : ∀ j, Fin (l j) → x.H.E)

private def fittedCellField (j : ℕ) : Space3 → InternalFibre →L[ℂ] InternalFibre :=
  Classical.choose (fittedSourceCellProjection_finite R massFloor high j (v j))

private theorem fittedCellField_spec (j : ℕ) :
    (∀ u : MomentumBundle, trialBundleLift x (fittedSourceCellTrial R massFloor high j (v j)) u
      =ᵐ[volume] fun P => fittedCellField R massFloor high v j P (u P)) ∧
    (∀ᵐ P ∂volume, IsStarProjection (fittedCellField R massFloor high v j P) ∧
      FiniteDimensional ℂ (fittedCellField R massFloor high v j P).toLinearMap.range ∧
        freeCellInternalCut c M j P * fittedCellField R massFloor high v j P =
          fittedCellField R massFloor high v j P) := by
  obtain ⟨_, ha, hp⟩ := Classical.choose_spec (fittedSourceCellProjection_finite R massFloor high j (v j))
  exact ⟨ha, hp.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- The finite orthonormal active columns in the same Cartesian momentum,
remaining-wave and spin coordinates as the original Fock waves. -/
def fittedSourceFrame : FibreFrame c M where
  rank j P := PointColumns.rank (pointColumns (fittedCellField R massFloor high v j P))
  column j P a n q s := PointColumns.vector (pointColumns (fittedCellField R massFloor high v j P)) a n s q
  orthonormal j := by
    filter_upwards [(fittedCellField_spec R massFloor high v j).2] with P hP
    intro a b
    let B := PointColumns.vector (pointColumns (fittedCellField R massFloor high v j P))
    have hB := (pointColumns_spec _ hP.1 hP.2.1).1
    rw [← internalInner_eq (B a) (B b) _ _
      (fun n s => Filter.EventuallyEq.rfl) (fun n s => Filter.EventuallyEq.rfl)]
    exact orthonormal_iff_ite.mp hB a b
  squareIntegrable j := ae_of_all _ fun P a =>
    hilbertRep_squareIntegrable (PointColumns.vector (pointColumns (fittedCellField R massFloor high v j P)) a)
  cellSupport j := by
    filter_upwards [(fittedCellField_spec R massFloor high v j).2] with P hP
    intro a n
    let A := fittedCellField R massFloor high v j P
    let b := PointColumns.vector (pointColumns A) a
    obtain ⟨v, hv⟩ := (pointColumns_spec A hP.1 hP.2.1).2.1 a
    have hb : freeCellInternalCut c M j P b = b := by
      rw [← show A v = b from hv]
      exact DFunLike.congr_fun hP.2.2 v
    exact maskFixed_support b hb n

/-- The columns give the original Fock waves of each free cell
of the fitted source projection. -/
theorem fittedSourceFrame_projects (lists : ∀ j, Fin (l j) → x.H.E) :
    (fittedSourceFrame R massFloor high lists).projects x (fittedSourceProjection R massFloor high lists) := by
  intro j v
  let A := fittedCellField R massFloor high lists j
  let p := withoutVacuum v
  let T := fittedSourceCellTrial R massFloor high j (lists j)
  let q := T p
  let u := trialPositiveBundle x p
  have haut : trialBundleLift x T u = trialPositiveBundle x q := trialBundleLift_apply x T p
  have hqv : q.val = cellProjection x M j (fittedSourceProjection R massFloor high lists v) := by
    let Q := fittedSourceCellProjection R massFloor high j (lists j)
    change Q (v - x.F.number.P {0} v) = _
    rw [map_sub, show Q (x.F.number.P {0} v) = 0 from
      DFunLike.congr_fun (fittedSourceCellProjection_vacuum R massFloor high j (lists j)).1 v, sub_zero]
    exact (DFunLike.congr_fun (fittedSourceProjection_cell R massFloor high lists j).1 v).symm
  have hin (n : ℕ) (s : Spins (n+1)) :
      ∀ᵐ P ∂volume, u P n s =ᵐ[volume]
        fun k => (trialNormalization c : ℂ) * fibreWave x v P n k s := by
    filter_upwards [trialPositiveBundle_ae x p n s, withoutVacuum_wave (x := x) v n] with P hu hv
    filter_upwards [hu, hv] with k hk hkv
    exact hk.trans (congrArg (fun w : Spins (n+1) → ℂ => (trialNormalization c : ℂ) * w s) hkv)
  have hout (n : ℕ) (s : Spins (n+1)) :
      ∀ᵐ P ∂volume, trialPositiveBundle x q P n s =ᵐ[volume]
        fun k => (trialNormalization c : ℂ) *
          fibreWave x (cellProjection x M j (fittedSourceProjection R massFloor high lists v)) P n k s := by
    have h := trialPositiveBundle_ae x q n s
    change ∀ᵐ P ∂volume, trialPositiveBundle x q P n s =ᵐ[volume]
      fun k => (trialNormalization c : ℂ) * fibreWave x q.val P n k s at h
    rwa [hqv] at h
  have happ := (fittedCellField_spec R massFloor high lists j).1 u
  rw [haut] at happ
  filter_upwards [(fittedCellField_spec R massFloor high lists j).2, happ,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hin n)),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hout n))] with P hP hA hi ho
  let B := PointColumns.vector (pointColumns (A P))
  let w := fibreWave x v P
  let b (a : Fin (PointColumns.rank (pointColumns (A P)))) : CellFrame.Fibre := fun n k s => B a n s k
  let κ : ℂ := trialNormalization c
  have hsum : trialPositiveBundle x q P = ∑ a, ⟪B a, u P⟫_ℂ • B a := by
    exact hA.trans ((pointColumns_spec _ hP.1 hP.2.1).2.2 _)
  have hinner (a : Fin (PointColumns.rank (pointColumns (A P)))) :
      ⟪B a, u P⟫_ℂ = κ * fibreInner (b a) w :=
    internalInner_trialNormalization (B a) (u P) (b a) w (fun n s => Filter.EventuallyEq.rfl) hi
  intro n
  apply ae_all_iff.mpr
  intro s
  have hs := hilbertColumn_sum_ae B (fun a => ⟪B a, u P⟫_ℂ) n s
  rw [← hsum] at hs
  filter_upwards [ho n s, hs] with k hk hcoef
  apply mul_left_cancel₀ (trialNormalization_ne_zero c)
  change κ * fibreWave x (cellProjection x M j (fittedSourceProjection R massFloor high lists v)) P n k s =
    κ * ∑ a, fibreInner (b a) w * b a n k s
  rw [← hk, hcoef, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hinner a, mul_assoc]

end QG.Scalar.Scattering.AnnularFrame
