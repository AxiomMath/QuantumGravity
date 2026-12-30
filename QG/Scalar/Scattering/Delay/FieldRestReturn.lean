import QG.Scalar.Scattering.Transport.FieldRadialAction
import QG.Scalar.Scattering.Transport.FieldSlotPhase

/-! Partition modulation and measurable truncation of the screened rest columns. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private SpectatorRest spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockCartesian lowerClock_cartesianMeasure LowerClockRestScreened
  lowerClock_screenedColumns lowerClock_restCoordinates lowerClock_restCoordinates_quasi
  lowerClock_cartesianReturn lowerClock_cartesianReturn_memLp
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_cartesianRow from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesian_massShell from QG.Scalar.Scattering.LowerClock.LowerClockCartesianConjugate
open private lowerClock_restFullMomentum lowerClock_restFullMomentum_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private radialReconstruct_pointwise_smul from QG.Scalar.Scattering.Radial.OccupationRadialValid

private theorem fieldRestPhase_ae (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (u : Lp ℂ 2 (spectatorRestVolume m n)) :
    (fieldRestPhase c ϑ π t u : SpectatorRest m n → ℂ) =ᵐ[spectatorRestVolume m n]
      fun z => signedPhaseFactor c π t (lowerClock_restFullMomentum c ϑ m n z) * u z :=
  fieldPacketPhase_ae _ c (lowerClock_restFullMomentum_quasi c ϑ m n).measurable π t u

/-- Apply the same partition phase to every screened spin column. -/
def fieldRestModulate (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (v : lowerClock_screenedColumns m n) :
    lowerClock_screenedColumns m n := by
  refine ⟨fun i => fieldRestPhase c ϑ π t (v.val i), ?_⟩
  change LowerClockRestScreened m n (fun i => fieldRestPhase c ϑ π t (v.val i))
  have hv : LowerClockRestScreened m n v.val := v.property
  filter_upwards [hv, ae_all_iff.mpr fun i => fieldRestPhase_ae c ϑ π t (v.val i)] with z hz hphase
  rw [funext hphase]
  exact spinScreened_const_mul _ hz

private theorem fieldRestReturn_momentum (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (z : LowerClockCartesian m n) (hz : massShell (c.hbar • z.2)) :
    lowerClock_restFullMomentum c ϑ m n (lowerClock_restCoordinates c ϑ m n z) =
      Fin.append z.2 z.1 := by
  change Fin.append (c.hbar⁻¹ • occupationLogMassShell ϑ
    (occupationLogMassCoordinates ϑ (c.hbar • z.2))) z.1 = _
  rw [occupationLogMassShell_coordinates ϑ hz, inv_smul_smul₀ c.quantum.ne']

/-- Cartesian return carries the rest-coordinate phase to the corresponding
phase on the physical active and spectator slots. -/
theorem fieldRestReturn (c : Constants) (ϑ : Cutoff) {m n : ℕ} (i : Spins (2+m))
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (v : lowerClock_screenedColumns m n) :
    lowerClock_cartesianRow c ϑ m n i (fieldRestModulate c ϑ π t v) =
      fieldSlotPhase c π t (lowerClock_cartesianRow c ϑ m n i v) := by
  let R := lowerClock_cartesianRow c ϑ m n i
  let V := fieldRestModulate c ϑ π t v
  have hR (u : lowerClock_screenedColumns m n) :
      (R u : LowerClockCartesian m n → ℂ) =ᵐ[lowerClock_cartesianMeasure m n]
        fun z => lowerClock_cartesianReturn c ϑ m n u.val z i :=
    (lowerClock_cartesianReturn_memLp c ϑ m n u.val u.property i).coeFn_toLp
  have hV : ∀ᵐ z ∂spectatorRestVolume m n, ∀ j : Spins (2+m),
      V.val j z = signedPhaseFactor c π t (lowerClock_restFullMomentum c ϑ m n z) * v.val j z :=
    ae_all_iff.mpr fun j => fieldRestPhase_ae c ϑ π t (v.val j)
  apply Lp.ext
  filter_upwards [hR V, hR v, fieldSlotPhase_ae c π t (R v),
    (lowerClock_restCoordinates_quasi c ϑ m n).ae hV, lowerClock_cartesian_massShell c m n]
    with z hRV hRv hphase hz hms
  change R V z = fieldSlotPhase c π t (R v) z
  rw [hRV, hphase, hRv]
  unfold lowerClock_cartesianReturn
  have he :
      (fun j : Spins (2+m) => V.val j (lowerClock_restCoordinates c ϑ m n z)) =
        signedPhaseFactor c π t (Fin.append z.2 z.1) •
          (fun j : Spins (2+m) => v.val j (lowerClock_restCoordinates c ϑ m n z)) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, hz j, fieldRestReturn_momentum c ϑ z hms]
  rw [he, radialReconstruct_pointwise_smul, mul_div_assoc]

private theorem fieldRestCut_memLp {m n : ℕ} {D : Set (SpectatorRest m n)}
    (hD : MeasurableSet D) (v : lowerClock_screenedColumns m n) (i : Spins (2+m)) :
    MemLp (D.indicator (v.val i : SpectatorRest m n → ℂ)) 2 (spectatorRestVolume m n) :=
  (Lp.memLp (v.val i)).indicator hD.nullMeasurableSet

/-- Truncate all the rest columns by the same measurable indicator. -/
def fieldRestCut {m n : ℕ} {D : Set (SpectatorRest m n)} (hD : MeasurableSet D)
    (v : lowerClock_screenedColumns m n) : lowerClock_screenedColumns m n := by
  let V (i : Spins (2+m)) := (fieldRestCut_memLp hD v i).toLp _
  refine ⟨V, ?_⟩
  change LowerClockRestScreened m n V
  have hv : LowerClockRestScreened m n v.val := v.property
  have hV : ∀ᵐ z ∂spectatorRestVolume m n, ∀ i : Spins (2+m), V i z = D.indicator (v.val i) z :=
    ae_all_iff.mpr fun i => (fieldRestCut_memLp hD v i).coeFn_toLp
  filter_upwards [hv, hV] with z hz hrep
  rw [funext hrep]
  by_cases hd : z ∈ D
  · simpa only [indicator_of_mem hd] using hz
  · have he : (fun i : Spins (2+m) => D.indicator (v.val i) z) = 0 :=
      funext fun i => indicator_of_notMem hd (v.val i)
    rw [he]
    intro j i
    exact Boson.screen_zero _

theorem fieldRestCut_ae {m n : ℕ} {D : Set (SpectatorRest m n)}
    (hD : MeasurableSet D) (v : lowerClock_screenedColumns m n) (i : Spins (2+m)) :
    ((fieldRestCut hD v).val i : SpectatorRest m n → ℂ) =ᵐ[spectatorRestVolume m n]
      D.indicator (v.val i) :=
  (fieldRestCut_memLp hD v i).coeFn_toLp

end QG.Scalar.Scattering
