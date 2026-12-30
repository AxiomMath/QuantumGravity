import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnExtension
import QG.Scalar.Laboratory.Communication.Apertures.BandInstalled
import QG.Scalar.Laboratory.Communication.Apertures.BandLoss
import QG.Scalar.Laboratory.Communication.Controllers.Demodulation

/-! The adjoint read of the normalized departure packet preserves the
square-summable column error on the full occupation enumeration. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson OccupationSeries
open private zeroExtendColumn_square_bound from QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnExtension
open private product_norm from QG.Scalar.Laboratory.Communication.Controllers.Demodulation

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {S : Sectors x.H} {j : ℕ}
  {T : x.H.E →L[ℂ] FrameSpace x.H}

omit [Fintype ι] in
private theorem packetVector_norm (E : Envelopes) (v : x.H.E) :
    ‖(packet_vector_memLp E j v).toLp _‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (product_norm E v _)

omit [Fintype ι] in
private theorem packetVector_sub_norm (E : Envelopes) (v u : x.H.E) :
    ‖(packet_vector_memLp E j v).toLp _ - (packet_vector_memLp E j u).toLp _‖ = ‖v - u‖ := by
  rw [← MemLp.toLp_sub]
  have h : ((packet_vector_memLp E j v).sub (packet_vector_memLp E j u)).toLp _ =
      (packet_vector_memLp E j (v - u)).toLp _ := by
    apply MemLp.toLp_congr
    exact ae_of_all _ fun X => (smul_sub (packet E j X) v u).symm
  rw [h]
  exact packetVector_norm E _

/-- At the departure date the lift has unit phase. The contracted read
of the normalized packet therefore inherits the input column error. -/
theorem BandReader.zeroExtendColumn_centreColumnError (hT : BandReader x S j T) (E : Envelopes)
    (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (v u : (ι → ℕ) → x.H.E) {C : ℝ}
    (h : ∀ b, ‖v b - x.J (u b)‖ ≤ C * decay b) :
    centreColumnError
      (x.J.symm ∘ zeroExtendColumn e
        (fun b => x.J (T.adjoint ((packet_vector_memLp E j (x.J.symm (v b))).toLp _))))
      (bandLift T (-(physicalS j)) j (fun i => packet_vector_memLp E j (zeroExtendColumn e u i)))
      ≤ ENNReal.ofReal (ResetGraph.squareFactor ι * C^2) := by
  unfold centreColumnError
  apply zeroExtendColumn_square_bound e (fun i => norm_nonneg _)
  intro i
  simp only [Function.comp_apply, bandLift, neg_add_cancel, mul_zero, cis,
    Complex.ofReal_zero, Complex.exp_zero, one_smul]
  by_cases hi : e i ∘ Sum.inr = 0
  · simp only [zeroExtendColumn, ite_eq_left hi, LinearIsometryEquiv.symm_apply_apply]
    let b := e i ∘ Sum.inl
    rw [← map_sub]
    refine (hT.adjoint_bound _).trans ?_
    rw [packetVector_sub_norm, ← x.J.norm_map, map_sub, x.J.apply_symm_apply]
    exact h b
  · have hz : (packet_vector_memLp E j (0 : x.H.E)).toLp _ = 0 :=
      norm_eq_zero.mp ((packetVector_norm E (0 : x.H.E)).trans norm_zero)
    simp only [zeroExtendColumn, ite_eq_right hi, hz, map_zero, sub_zero, norm_zero, le_refl]

end QG.Scalar.Measurements.Laboratory
