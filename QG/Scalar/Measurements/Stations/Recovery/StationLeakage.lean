import QG.Scalar.Measurements.Stations.Recovery.StationPurification
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedRead
import QG.ScalarModel.BlackHoles.Access
import QG.ScalarModel.Communication

/-! A pure-input information bound controls the same channel on arbitrary idle systems. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression

set_option autoImplicit false

private theorem extract_compress_return {H K F R A B X Y : Hilbert}
    [FiniteDimensional ℂ K.E] (S : Split H F X) (S' : Split K F Y)
    (J : Split H R A) (J' : Split K R B) (Φ : Channel H K) (D : Channel F R)
    (T : Op B) :
    (extract S S' Φ).pull ((compress S' J' D).pull T) =
      (compress S J D).pull ((extract J J' Φ).pull T) := by
  apply station_finiteLeftTestExt J' ((extract S S' Φ).pull.comp (compress S' J' D).pull)
    ((compress S J D).pull.comp (extract J J' Φ).pull) _ T
  intro P Q
  simp only [ContinuousLinearMap.comp_apply, compress_product,
    (extract_action S S' Φ).2.2.2, (extract_action J J' Φ).2.2.2, identityOp, id_eq]

/-- A uniform bound on pure inputs with reference dimension at most the
input dimension gives the same idle mutual-information bound for every
reference and every mixed joint input. -/
theorem station_idleMutual_of_pure_finiteReference {H K : Hilbert}
    [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (Φ : Channel H K) (δ : ℝ)
    (h : ∀ (F X Y : Hilbert) [FiniteDimensional ℂ F.E],
      Module.finrank ℂ F.E ≤ Module.finrank ℂ H.E →
      ∀ (S : Split H F X) (S' : Split K F Y) (ω : State X), Pure ω →
        ∃ (σ : State Y) (I : ℝ≥0∞), Reduced (extract S S' Φ).pull ω σ ∧
          Comm.quantumInfo S' σ I ∧ I ≤ ENNReal.ofReal δ) :
    IdleMutual Φ.pull δ := by
  intro R A B J J' ρ
  obtain ⟨F, X, S, D, ω, hF, hdim, hω, hρ⟩ := station_finiteReferencePurification J ρ
  let : FiniteDimensional ℂ F.E := hF
  obtain ⟨Y, ⟨S'⟩⟩ := hasSplit K F
  let : FiniteDimensional ℂ Y.E := finiteDimensional_split S'
  obtain ⟨σ, I, hσ, hI, hδ⟩ := h F X Y hdim S S' ω hω
  obtain ⟨k, r, π, hk, hr, hπ, hrel⟩ := hI
  let C := compress S' J' D
  have hOutput : Reduced (extract J J' Φ).pull ρ (pushed C σ) := by
    intro T
    rw [pushed_reduced, hσ, extract_compress_return S S' J J' Φ D, ← hρ]
  refine ⟨(extract J J' Φ).pull, pushed C σ, pushed D r, k, pushed C π,
    extract_action J J' Φ, hOutput, pushed_right S' J' D hr, pushed_left S' J' D hk,
    pushed_product S' J' D hπ, ?_⟩
  calc
    relative (pushed C σ) (pushed C π) ≤ relative σ π :=
      QG.Scalar.Laboratory.MarkedRead.relative_le_finite_source C σ π
        (pushed C σ) (pushed C π) (pushed_reduced C σ) (pushed_reduced C π)
    _ = I := hrel
    _ ≤ ENNReal.ofReal δ := hδ

end QG.Scalar.Measurements.Stations
