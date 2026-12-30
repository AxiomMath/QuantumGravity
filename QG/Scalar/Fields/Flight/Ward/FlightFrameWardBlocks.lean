import QG.Scalar.Fields.Flight.Ward.FlightFrameWardModes
import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

noncomputable section
open Set
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

/-! Entrywise Ward symbols for the polar columns and inverse momentum matrix. -/

open private seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative

open FlightFrameWardSymbol (const)

set_option autoImplicit false

theorem flight_frame_ward_blocks {ι : Type} {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ b : ℝ} {z : ι → Label} {U : Set QuotientPoint}
    (P : ∀ i, SeedDiamondRawInputs e (z i) τ b) (Q : ι → QuotientPoint → QuotientPoint)
    (hr : FlightFrameWardSymbol ι U (fun i _ q => (Q i q).2))
    (hk : FlightFrameWardSymbol ι U (fun i _ q => (P i).fields.k (Q i q)))
    (hV : FlightFrameWardSymbol ι U (fun i _ q => (P i).fields.V (Q i q)))
    (hF : FlightFrameWardSymbol ι U (fun i _ q => radialSliceDeriv (P i).fields.φ (Q i q)))
    (hg : FlightFrameWardSymbol ι U (fun i _ q => monopoleG (P i) (Q i q)))
    (hd : FlightFrameWardSymbol ι U
      (fun i j q => ((seedHighPolarM (P i) (angular j) (Q i q)).det)⁻¹)) :
    ∀ a b : Fin 2,
      FlightFrameWardSymbol ι U (fun i j q => seedHighPolarB (P i) (angular j) (Q i q) a b) ∧
      FlightFrameWardSymbol ι U (fun i j q => (seedHighPolarM (P i) (angular j) (Q i q))⁻¹ a b) := by
  obtain ⟨ha, _, _, hA, _, _, _⟩ := flight_frame_ward_modes (ι := ι) (U := U) c
  have hX : FlightFrameWardSymbol ι U (fun i j q => seedHighPolarX (P i) (angular j) (Q i q)) :=
    hA.mul hr
  have hY : FlightFrameWardSymbol ι U (fun i j q => seedHighPolarY (P i) (angular j) (Q i q)) :=
    ((ha.mul (hr.pow 2)).mul hF).div (const (2:ℝ)⁻¹)
  have hW : FlightFrameWardSymbol ι U (fun i j q => seedHighPolarW (P i) (angular j) (Q i q)) :=
    ((ha.div (const c.gamma⁻¹)).mul
      ((ha.add (const 1) |>.mul hr |>.mul hk).sub ((const 3).mul hV))).add
      (ha.div (const (4:ℝ)⁻¹) |>.mul hV |>.mul (hr.pow 2) |>.mul (hF.pow 2))
  have hColumns (a b : Fin 2) :
      FlightFrameWardSymbol ι U (fun i j q => seedHighPolarB (P i) (angular j) (Q i q) a b) := by
    fin_cases a <;> fin_cases b
    · exact hX
    · exact const 0
    · exact hY
    · exact hg
  have hEntries (a b : Fin 2) :
      FlightFrameWardSymbol ι U (fun i j q => seedHighPolarM (P i) (angular j) (Q i q) a b) := by
    fin_cases a <;> fin_cases b
    · exact (hX.pow 2).add (hY.pow 2)
    · exact hW
    · exact (((const 2).mul hY).mul hg).sub hW
    · exact hg.pow 2
  have hAdjugate (a b : Fin 2) :
      FlightFrameWardSymbol ι U
        (fun i j q => (seedHighPolarM (P i) (angular j) (Q i q)).adjugate a b) := by
    fin_cases a <;> fin_cases b
    · simpa [Matrix.adjugate_fin_two] using hEntries 1 1
    · simpa [Matrix.adjugate_fin_two] using (hEntries 0 1).neg
    · simpa [Matrix.adjugate_fin_two] using (hEntries 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hEntries 0 0
  intro a b
  refine ⟨hColumns a b, ?_⟩
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
    hd.mul (hAdjugate a b)

theorem flight_frame_ward_zero_det {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ b : ℝ} {z : Label}
    (P : SeedDiamondRawInputs e z τ b) (q : QuotientPoint) :
    (seedHighPolarM P 0 q).det = 0 := by
  norm_num [Matrix.det_fin_two, seedHighPolarM, seedHighPolarX, seedHighPolarY,
    seedHighPolarW, polarEntries, polarA]

end QG.Scalar.Fields
