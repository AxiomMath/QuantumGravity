import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries

/-! Move unchanged active legs to the spectator factor before applying
a compact Cartesian row, then return them to the labelled annulus. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

section Compression

variable {A B X Y : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private def compressRow (I : A →L[ℂ] X) (O : B →L[ℂ] Y) (T : X →L[ℂ] Y) :
    A →L[ℂ] B :=
  O.adjoint.comp (T.comp I)

omit [CompleteSpace A] [CompleteSpace X] in
private theorem compressRow_norm_le (I : A →L[ℂ] X) (O : B →L[ℂ] Y) (T : X →L[ℂ] Y)
    (hI : ‖I‖ ≤ 1) (hO : ‖O‖ ≤ 1) : ‖compressRow I O T‖ ≤ ‖T‖ := by
  calc
    ‖compressRow I O T‖ ≤ ‖O.adjoint‖ * ‖T.comp I‖ :=
      O.adjoint.opNorm_comp_le _
    _ ≤ 1 * (‖T‖ * 1) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hO ((T.opNorm_comp_le I).trans
        (mul_le_mul_of_nonneg_left hI (norm_nonneg T))) (norm_nonneg _) zero_le_one
    _ = ‖T‖ := by simp

private theorem compressRow_adjoint (I : A →L[ℂ] X) (O : B →L[ℂ] Y) (T : X →L[ℂ] Y) :
    (compressRow I O T).adjoint = compressRow O I T.adjoint := by
  simp only [compressRow, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace A] [CompleteSpace X] in
private theorem compressRow_tendsto {α : Type*} {l : Filter α}
    (I : A →L[ℂ] X) (O : B →L[ℂ] Y) (T : α → (X →L[ℂ] Y))
    (U : α → (A →L[ℂ] B)) (hU : ∀ t, U t = compressRow I O (T t))
    (hT : ∀ u, Tendsto (fun t => T t u) l (𝓝 0)) (v : A) :
    Tendsto (fun t => U t v) l (𝓝 0) := by
  have h := (O.adjoint.continuous.tendsto 0).comp (hT (I v))
  rw [map_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun t => (congrArg (fun R : A →L[ℂ] B => R v) (hU t)).symm

end Compression

variable {V : Set Space3} (s d o i : ℕ)

local notation "σ" => trialChangedLegSpectators (trialAnnularSpectators V d) s
private def trialAnnularChangedLegIsometry (hV : MeasurableSet V) (j : ℕ) :
    TrialAnnularLabels V (s+j) d →ₗᵢ[ℂ] TrialActiveSpinL2 σ j :=
  (trialChangedLegCarrier (trialAnnularSpectators V d) s j).toLinearIsometry.comp
    (trialAnnularCarrier hV (s+j) d)

variable (hV : MeasurableSet V)

private def trialAnnularChangedLegMap (j : ℕ) :
    TrialAnnularLabels V (s+j) d →L[ℂ] TrialActiveSpinL2 σ j :=
  (trialAnnularChangedLegIsometry s d hV j).toContinuousLinearMap

private theorem trialAnnularChangedLegMap_norm_le (j : ℕ) :
    ‖trialAnnularChangedLegMap s d hV j‖ ≤ 1 :=
  (trialAnnularChangedLegIsometry s d hV j).norm_toContinuousLinearMap_le

local notation "C" => trialAnnularChangedLegMap s d hV

/-- Carry a Cartesian row on the changed legs to the measured annular
input and output. Inactive and unchanged active legs stay in the
spectator measure of the given row. -/
def trialAnnularChangedLegRow (T : TrialActiveSpinL2 σ i →L[ℂ] TrialActiveSpinL2 σ o) :
    TrialAnnularLabels V (s+i) d →L[ℂ]
      TrialAnnularLabels V (s+o) d :=
  compressRow (C i) (C o) T

theorem trialAnnularChangedLegRow_norm_le (T : TrialActiveSpinL2 σ i →L[ℂ] TrialActiveSpinL2 σ o) :
    ‖trialAnnularChangedLegRow s d o i hV T‖ ≤ ‖T‖ :=
  compressRow_norm_le (C i) (C o) T (trialAnnularChangedLegMap_norm_le s d hV i)
    (trialAnnularChangedLegMap_norm_le s d hV o)

theorem trialAnnularChangedLegRow_adjoint (T : TrialActiveSpinL2 σ i →L[ℂ] TrialActiveSpinL2 σ o) :
    (trialAnnularChangedLegRow s d o i hV T).adjoint =
      trialAnnularChangedLegRow s d i o hV T.adjoint :=
  compressRow_adjoint (C i) (C o) T

theorem trialAnnularChangedLegRow_tendsto {α : Type*} {l : Filter α}
    (T : α → (TrialActiveSpinL2 σ i →L[ℂ] TrialActiveSpinL2 σ o))
    (hT : ∀ u, Tendsto (fun t => T t u) l (𝓝 0))
    (v : TrialAnnularLabels V (s+i) d) :
    Tendsto (fun t => trialAnnularChangedLegRow s d o i hV (T t) v) l (𝓝 0) :=
  compressRow_tendsto (C i) (C o) T (fun t => trialAnnularChangedLegRow s d o i hV (T t))
    (fun _ => rfl) hT v

end QG.Scalar.Scattering
