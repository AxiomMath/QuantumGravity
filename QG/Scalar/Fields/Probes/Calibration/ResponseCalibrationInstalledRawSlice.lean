import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledAnchorChart
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledAnchorProfiles
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCountProjection

/-! The literal installed scattering slice on the single raw spectator list. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal Fields
open private einsteinExterior_integrableRows from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- The divided selected scattering slice as a raw Fock row, with the original two endpoint
occupations, exact active spectator count and seven dyadic divisions. The full fixed-anchor
mode integral precedes the anchor integral. -/
theorem einsteinKernel_slice_rawPosition (hL : 0 < L) (x : Realized c)
    (d s q : ℕ) (v w : x.H.E) :
    ⟪w, (einsteinKernel c B hL e).slice x d (s,q) v⟫_ℂ =
      ∫ y : Space3, (↑(((2 : ℝ)^d)^7) : ℂ)⁻¹ *
        ∫ z, installedRawRowIntegrand x.F (einsteinRawPositionKernel B (L := L) e y) v w z
          ∂((dm (o+2)).prod (dm (i+2))).prod
            ((dm (s+q)).restrict (installedSpectatorCount (unitBand j) s (s+q))) := by
  let P := einsteinKernel c B hL e
  let r : ℝ := 2^d
  let μ := interiorChartMeasure (unitBand j) s q o i
  let O (a : Spins (o+2)) := einsteinOutsideOutgoing B e x (s := s) (q := q) w a
  let I (a : Spins (o+2)) (b : Spins (i+2)) :=
    einsteinOutsideIncoming B (L := L) e x (s := s) (q := q) v a b
  let A (a : Spins (o+2)) (b : Spins (i+2)) (p : InteriorChart s q o i × Space3) :=
    conj (responseCalibrationInstalledInverseFourier (fun k => O a (p.1,k)) p.2) *
      (cis ⟪einsteinInteriorShift p.1,p.2⟫_ℝ *
        responseCalibrationInstalledInverseFourier (fun k => I a b (p.1,k)) p.2)
  have hIntegrable (a : Spins (o+2)) (b : Spins (i+2)) :
      Integrable (fun y : Space3 => ∫ z, A a b (z,y) ∂μ) := by
    have ho : MemLp (O a) 2 (μ.prod volume) := einsteinOutsideOutgoing_memLp B e x s q a w
    have hi : MemLp (I a b) 2 (μ.prod volume) :=
      einsteinOutsideIncoming_memLp B e hL x s q a b v
    have h := (responseCalibration_installedOutside_memLpShiftPair ho hi
      (einsteinExterior_integrableRows B.1 ho (fun z hz => by
        simp [O,einsteinOutsideOutgoing,einsteinOutsideWeight,hz]))
      (einsteinExterior_integrableRows B.1 hi (fun z hz => by
        simp [I,einsteinOutsideIncoming,einsteinOutsideWeight,hz]))
      (einsteinInteriorShift_measurable s q o i)).1
    exact Integrable.integral_prod_right h
  rw [einsteinKernel_slice_position B e hL x]
  change (trialDividedLadderFactor r (o+2) (i+2) s : ℂ) *
    (∑ a : Spins (o+2), ∑ b : Spins (i+2), ∫ y : Space3, ∫ z, A a b (z,y) ∂μ) = _
  simp_rw [← integral_finsetSum _ (fun b _ => hIntegrable _ b)]
  rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hIntegrable a b)),
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let K := einsteinRawPositionKernel B (L := L) e y
  have hInt : Integrable (installedRawRowIntegrand (m := s+q) x.F K v w)
      (((dm (o+2)).prod (dm (i+2))).prod
        ((dm (s+q)).restrict (installedSpectatorCount (unitBand j) s (s+q)))) :=
    (einsteinRawPositionKernel_integrable B e hL x (s+q) v w y).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have hRaw := P.installedLabelledRawRow x hr s q K v w
    (einsteinRawPositionKernel_support B e hL y) hInt
  have hAnchor : (∑ a : Spins (o+2), ∑ b : Spins (i+2), ∫ z, A a b (z,y) ∂μ) =
      ∫ z, installedLabelledRowIntegrand (s := s) (q := q) x.F (unitBand j) K v w z
        ∂((dm (o+2)).prod (dm (i+2))).prod (spectatorMeasure (unitBand j) s q) := by
    rw [installedLabelledRow_anchorChart x s q o i K v w hRaw.1]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply integral_congr_ae
    exact ae_of_all _ fun z => einsteinOutside_anchorProfiles B e hL x s q v w a b z y
  change (trialDividedLadderFactor r (o+2) (i+2) s : ℂ) * _ = _
  rw [hAnchor]
  exact hRaw.2

/-- Equivalently, the raw slice uses the full Cartesian mode measure and
the original annular count projection on each endpoint. -/
theorem einsteinKernel_slice_rawPosition_projected (hL : 0 < L) (x : Realized c)
    (d s q : ℕ) (v w : x.H.E) :
    let V := unitBand_measurable j
    let u := trialAnnularProjection x.F V (s+(i+2)) q v
    let t := trialAnnularProjection x.F V (s+(o+2)) q w
    ⟪w, (einsteinKernel c B hL e).slice x d (s,q) v⟫_ℂ =
      ∫ y : Space3, (↑(((2 : ℝ)^d)^7) : ℂ)⁻¹ *
        ∫ z, installedRawRowIntegrand x.F (einsteinRawPositionKernel B (L := L) e y) u t z
          ∂((dm (o+2)).prod (dm (i+2))).prod (dm (s+q)) := by
  intro V u t
  rw [einsteinKernel_slice_rawPosition B e hL x d s q v w]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  exact congrArg (fun I : ℂ => (↑(((2 : ℝ)^d)^7) : ℂ)⁻¹ * I)
    (installedRawRow_countProjection x.F V (o+2) (i+2) s q
      (einsteinRawPositionKernel B (L := L) e y) v w
      (einsteinRawPositionKernel_support B e hL y))

/-- The original gated entry is the sum of the raw position rows and
their conjugate partners at the original dyadic scale and exact counts. -/
theorem einsteinKernel_entry_hasSum_rawPosition (x : Realized c)
    (W : Canonical.RadialDelay.Windows) (start D : ℝ) (d : ℕ) (hl : Late c W d)
    (B : Assignment (W.stage (2^d))) (e : {e // e ∈ terms c B})
    (hL : 0 < L) (v w : x.H.E) :
    let r : ℝ := 2^d
    let p := Fintype.card (TrialNegativeSlots e.val.1) + 2
    let n := Fintype.card (TrialPositiveSlots e.val.1) + 2
    let row (s q : ℕ) (u t : x.H.E) :=
      ∫ y : Space3, (↑(r^7) : ℂ)⁻¹ *
        ∫ z, installedRawRowIntegrand x.F (einsteinRawPositionKernel B (L := L) e y) u t z
          ∂((dm p).prod (dm n)).prod
            ((dm (s+q)).restrict (installedSpectatorCount (unitBand (W.stage r)) s (s+q)))
    HasSum (fun z : ℕ × ℕ => (↑(r^2) : ℂ) *
      (row z.1 z.2 (gated x W start D d v) (gated x W start D d w) +
        conj (row z.1 z.2 (gated x W start D d w) (gated x W start D d v))))
      ⟪w, (einsteinKernel c B hL e).entry x W start D d v⟫_ℂ := by
  intro r p n row
  refine ((einsteinKernel c B hL e).entry_hasSum x W start D d hl v w).congr_fun fun z => ?_
  rw [einsteinKernel_slice_rawPosition B e hL x d z.1 z.2,
    einsteinKernel_slice_rawPosition B e hL x d z.1 z.2]

end QG.Scalar.Scattering.ParticleCalibration
