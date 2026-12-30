import QG.Scalar.Integration.Placement.RegisteredOccupiedSum

/-! Diagonal compression of a full boundary generator to its adjacent slabs. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Recognition Scattering
open Canonical.CellFrame (decaysOnFree)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private decay_mul_left decay_mul_right from QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay
open private signed_compression_motion from QG.Scalar.Integration.Splitting.RegisteredRowMotion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- Keep the two diagonal blocks of the same full boundary generator. -/
def slowDiagonal (c : Constants) (B : ℝ) (j : ℕ) (K : Op completedHilbert) : Op completedHilbert :=
  let I (i : ℕ) : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicSlab B i)
  I j * K * I j + I (j+1) * K * I (j+1)

private theorem sandwich_compression {H : Hilbert} {P Q K : Op H}
    (hPQ : Commute P Q) (hK : P * K * P = K) :
    P * (Q * K * Q) * P = Q * K * Q := by
  calc
    P * (Q * K * Q) * P = (P * Q) * K * (Q * P) := by simp only [mul_assoc]
    _ = (Q * P) * K * (P * Q) := congrArg₂ (fun L R => L * K * R) hPQ.eq hPQ.eq.symm
    _ = Q * (P * K * P) * Q := by simp only [mul_assoc]
    _ = Q * K * Q := by rw [hK]

/-- Each compression keeps both original supports and the signed radial motion. -/
theorem OccupiedBlock.slowDiagonal_of_full {c : Constants} {W : Windows} {Ec B : ℝ}
    (hB : 0 < B) {j : ℕ} {K : Op completedHilbert}
    (h : OccupiedBlock c W Ec (rareReturn_outerDyadicBoundaryWindow B j) K) :
    OccupiedBlock c W Ec (rareReturn_outerDyadicBoundaryWindow B j) (slowDiagonal c B j K) := by
  let A := slowDiagonal c B j K
  let P := occupiedProjection c W Ec
  let J : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j)
  let E : Spectrum completedHilbert := (base c).F.energy
  let I i := E.P (rareReturn_outerDyadicSlab B i)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hSelf (i : ℕ) : IsSelfAdjoint (I i * K * I i) := by
    have hStar : IsSelfAdjoint (I i) := E.symm _ (hI i)
    simp only [IsSelfAdjoint, star_mul, hStar.star_eq, h.self.star_eq, mul_assoc]
  have hP (i : ℕ) : Commute P (I i) := occupiedProjection_commutes_energy c W Ec (hI i)
  have hJI (i : ℕ) : Commute J (I i) := by
    change E.P _ * E.P _ = E.P _ * E.P _
    rw [← E.inter _ _ hJ (hI i), ← E.inter _ _ (hI i) hJ, inter_comm]
  have hSupport (Q : Op completedHilbert) (hQ : Q * K * Q = K)
      (hComm : ∀ i, Commute Q (I i)) : Q * A * Q = A := by
    change Q * (I j * K * I j + I (j+1) * K * I (j+1)) * Q =
      I j * K * I j + I (j+1) * K * I (j+1)
    rw [mul_add, add_mul, sandwich_compression (hComm j) hQ,
      sandwich_compression (hComm (j+1)) hQ]
  refine ⟨(hSelf j).add (hSelf (j+1)), hSupport J h.window hJI, hSupport P h.carrier hP, ?_⟩
  intro M
  have hLeft := signed_compression_motion M (hI j) K (h.motion M)
  have hRight := signed_compression_motion M (hI (j+1)) K (h.motion M)
  let K₁ : Op (base c).H := I j * K * I j
  let K₂ : Op (base c).H := I (j+1) * K * I (j+1)
  change Function.Commute (Complex.I • (K₁ + K₂) : Op (base c).H) (M.act (base c))
  intro v
  simp only [smul_add, add_apply, M.act_add]
  exact congrArg₂ (· + ·) (hLeft v) (hRight v)

/-- The slab projections commute with the same free evolution. -/
theorem slowDiagonal_free (c : Constants) {B : ℝ} (hB : 0 < B) (j : ℕ) (K : Op completedHilbert)
    (hFree : decaysOnFree (base c) K) : decaysOnFree (base c) (slowDiagonal c B j K) := by
  let I (i : ℕ) : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicSlab B i)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hDecay (i : ℕ) : decaysOnFree (base c) (I i * K * I i) :=
    decay_mul_right (x := base c) (decay_mul_left (x := base c) (I i) hFree)
      (fun t => ContinuousLinearMap.ext (delayFreeCommutation_of_energyProjection (base c) (hI i) t))
  intro out v
  have hSum := (hDecay j out v).add (hDecay (j+1) out v)
  rw [add_zero] at hSum
  exact hSum.congr fun _ => rfl

theorem slowDiagonal_field (c : Constants) {B : ℝ} (hB : 0 < B) (j : ℕ) (K : Op completedHilbert)
    (out : Bool) (hField : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) K) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (slowDiagonal c B j K) := by
  let I (i : ℕ) : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicSlab B i)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hTerm (i : ℕ) : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (I i * K * I i) := by
    have hAction := fieldFamilies_energy (base c) (hI i) out
    exact (hAction.mul hField).mul hAction
  exact (hTerm j).add (hTerm (j+1))

end QG.Scalar.Integration.RegisteredSplitting
