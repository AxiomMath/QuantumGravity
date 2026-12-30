import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingTransportScale
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingCompression
import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedPullback
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! Transfer the unit working compression error to the scaled inserted columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {j n : ℕ}

/-- The unit zero-column compression supplies one contraction on the scaled
remainder. For every column list and unit phase, its transported discrepancy
is exactly the original compression discrepancy on the pulled-back list. -/
theorem exists_workingLift_centreColumnError (E₀ : Equipment w₀ 1 n)
    (E : Equipment w (physicalS j) n) (D : Ordinary E.modes)
    (hD : D = ScaledSpares.stageOrdinary E₀ E)
    (T : x.H.E →L[ℂ] FrameSpace x.H) (env : Envelopes) (G : Unitary x.H x.H)
    (hQ : ‖insertedPullback x E₀.B j T env G‖ ≤ 1) :
    let Q := insertedPullback x E₀.B j T env G
    ∃ R : Op D.rem, ‖R‖ ≤ 1 ∧ ∀ (u : ℕ → x.H.E) (z : ℂ), ‖z‖ = 1 →
      let v := (E₀.B.scaling (physicalS j)).symm ∘ u
      centreColumnError (fun i => z • x.J (insertPacket T env j (u i)))
        (fun i => z • G (workingSpectator D.toColumns R (u i))) =
        centreColumnError (Q ∘ v)
          (workingSpectator E₀.D.toColumns (workingZeroCompression E₀.D.toColumns Q) ∘ v) := by
  subst D
  intro Q
  let R := workingZeroCompression E₀.D.toColumns Q
  refine ⟨R, (workingZeroCompression_norm_le _ _).trans hQ, ?_⟩
  intro u z hz v
  let V := E₀.B.scaling (physicalS j)
  have hV (i : ℕ) : V (v i) = u i := V.apply_symm_apply (u i)
  have hInserted (i : ℕ) : x.J (insertPacket T env j (u i)) = G (V (Q (v i))) := by
    rw [← hV i]
    exact (insertedPullback_apply env G (v i)).symm
  have hSpectator (i : ℕ) :
      workingSpectator (ScaledSpares.stageOrdinary E₀ E).toColumns R (u i) =
        V (workingSpectator E₀.D.toColumns R (v i)) := by
    rw [← hV i]
    exact workingSpectator_scaledColumns_apply E₀.B (physicalS j) E₀.D.toColumns R (v i)
  unfold centreColumnError
  apply tsum_congr
  intro i
  have hDifference := congrArg₂ (fun p q : x.H.E => z • p - z • G q) (hInserted i) (hSpectator i)
  have hNorm (p q : x.H.E) : ‖z • G (V p) - z • G (V q)‖ = ‖p - q‖ := by
    rw [← smul_sub, norm_smul, hz, one_mul, ← map_sub, G.norm_map, ← map_sub, V.norm_map]
  exact congrArg (fun a : ℝ => ENNReal.ofReal (a ^ 2))
    ((congrArg (fun a : x.H.E => ‖a‖) hDifference).trans (hNorm _ _))

end QG.Scalar.Measurements.Laboratory
