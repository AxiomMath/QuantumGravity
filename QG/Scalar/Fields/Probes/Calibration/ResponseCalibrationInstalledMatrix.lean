import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandSlices
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationEinstein

/-! The installed calibration matrix on its original labelled occupations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition FittedCartesianSymmetry FittedTaylorWickSymmetry
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private spectatorOutgoing spectatorOutgoing_preserving from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

open private spinTensor spinDelta trialSignedTail_eq from
  QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialPairEnergyWeights from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier

variable {c : Constants} (x : Realized c) {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The momentum matrix of the installed divided slice on both original
occupations. The inactive spectator count enters the measure, and the
active spectator count enters both wave restrictions and the divided
ladder coefficient. -/
theorem BandKernel.slice_cartesianMatrix (P : BandKernel c j) (d s q : ℕ)
    (v w : x.H.E) :
    ⟪w, P.slice x d (s,q) v⟫_ℂ =
      (trialDividedLadderFactor (2^d) (P.o+2) (P.i+2) s : ℂ) *
      ∫ y : RowOutput s q P.o, (∑ a : Spins (P.o+2),
        conj (inputWave x.F (unitBand j) w (rowOut c y) a) *
          ∑ b : Spins (P.i+2), ∫ z : Shell P.i × Space3,
            P.K a b ((rowOut c y).2, (rowIn c y z).2) *
              inputWave x.F (unitBand j) v (rowIn c y z) b ∂incomingMeasure P.i)
        ∂rowMeasure c (unitBand j) s q P.o := by
  let V := unitBand j
  let hV := unitBand_measurable j
  let O := trialAnnularFockChangedLegInput x.F hV s q (P.o+2)
  let I := trialAnnularFockChangedLegInput x.F hV s q (P.i+2)
  let T := totalRow (c := c) (V := V) (width_pos j).le P.measurable P.bound P.radius s q
  have hSlice := cartesianSlice_eq x hV (width_pos j).le P.measurable P.bound P.radius s q (2^d)
  unfold BandKernel.slice
  rw [hSlice, smul_apply, inner_smul_right]
  congr 1
  change ⟪w, O.adjoint (T (I v))⟫_ℂ = _
  rw [O.adjoint_inner_right, L2.inner_def]
  let e := spectatorOutgoing c (S := Spectator s q) (m := P.o+1)
  have he := spectatorOutgoing_preserving c (spectatorMeasure V s q) (m := P.o+1)
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [row_ae (c := c) (V := V) (width_pos j).le P.measurable P.bound P.radius s q (I v),
    he.quasiMeasurePreserving.ae (changedLegInput_ae x.F hV s q (P.o+2) w),
    incoming_ae (V := V) c s q P.o P.i (changedLegInput_ae x.F hV s q (P.i+2) v)]
    with y hy hw hv
  change ⟪O w (rowOut c y), T (I v) (rowOut c y)⟫_ℂ = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [RCLike.inner_apply, mul_comm]
  have hw' : O w (rowOut c y) a = _ := hw a
  have hy' : T (I v) (rowOut c y) a = _ := hy a
  rw [hw', hy']
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  have hz' : I v (rowIn c y z) b = _ := hz b
  rw [hz']

section SelectedTerm

variable (c) (B : Assignment j) {L : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

/-- The selected Taylor form is evaluated on its own three translated columns. The first
and second quadratic pairs occupy slots zero and one. -/
def einsteinPositionCoefficient (y : Space3) (a : Spins (o+2)) (b : Spins (i+2))
    (u : Shell (o+2)) (v : Shell (i+2)) : ℂ :=
  (fourierNormalization : ℂ)^2 *
    (cis ⟪y,v 0-u 0⟫_ℝ * spinDelta (a 0) (b 0)) *
    (cis ⟪y,v 1-u 1⟫_ℝ * trialLocalizedGram (patch L) (fun _ => 1)
      (pairTaper B.2.1) (u 1) (v 1) (a 1) (b 1)) *
    (exteriorWeight B e.val.1 (u,v) : ℂ) *
    (trialPairEnergyWeights c (u 0) (v 0) (u 1) (v 1) : ℂ) *
    e.val.2 (fun t =>
      cis ⟪y,trialSignedTail e.val.1 u v t⟫_ℝ •
        trialTaylorColumn (patch_measurable L) (measurable_const (a := (1 : ℝ)))
          (bandMask_measurable j) (fun _ => ⟨zero_le_one, le_rfl⟩)
          (bandMask_bounds j) (bandMask_compact j) c
          (trialSignedTail e.val.1 a b t) (trialSignedTail e.val.1 u v t))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
/-- Before imposing momentum conservation the selected scattering position coefficient has
the full signed phase, with one normalized Fourier column for each member of the outside
pair. -/
theorem einsteinPositionCoefficient_eq (hL : 0 < L) (y : Space3)
    (a : Spins (o+2)) (b : Spins (i+2)) (u : Shell (o+2)) (v : Shell (i+2)) :
    einsteinPositionCoefficient c B (L := L) e y a b u v =
      (fourierNormalization : ℂ)^2 * cis ⟪y,(∑ t, v t) - ∑ t, u t⟫_ℝ *
        (einsteinKernel c B hL e).K a b (u,v) := by
  have hEigen := (terms_spec c B).1 e.val e.property
  unfold einsteinPositionCoefficient
  rw [trialLocalizedTaylorCoeff_phase (patch_measurable L)
    (measurable_const (a := (1 : ℝ))) (bandMask_measurable j)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (bandMask_bounds j) (bandMask_compact j)
    e.val.2 hEigen c (trialSignedTail e.val.1 a b) (trialSignedTail e.val.1 u v) y]
  rw [← trialSignedTail_full_sum e.val.1 u v, inner_add_right, inner_add_right,
    cis_add_delay, cis_add_delay]
  change _ = _ * coefficient B e.val.1 L e.val.2 c a b (u,v)
  unfold coefficient density spinTensor column tailKernel
  simp_rw [← trialSignedTail_eq]
  simp only [Fin.tail, Fin.succ_zero_eq_one]
  ring

end SelectedTerm

/-- All binomial normalizations in the two restricted waves combine with
the divided ladder coefficient at the full incoming and outgoing
occupations. The two spectator factorials are still separate. -/
theorem BandKernel.slice_ladder_normalization (P : BandKernel c j) (r : ℝ) (s q : ℕ) :
    trialDividedLadderFactor r (P.o+2) (P.i+2) s *
        Real.sqrt (((s+(P.o+2)+q).choose (s+(P.o+2))) : ℝ) *
        Real.sqrt (((s+(P.i+2)+q).choose (s+(P.i+2))) : ℝ) =
      Real.sqrt (((s+(P.o+2)+q).factorial : ℝ) *
        ((s+(P.i+2)+q).factorial : ℝ)) /
        ((s.factorial : ℝ) * q.factorial * r^7) := by
  have hdegree : (P.o+2) + (P.i+2) = 7 := by have := P.degree; omega
  have hf (p : ℕ) :
      ((p+q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) =
        ((p+q).factorial : ℝ) := by
    exact_mod_cast (show (p+q).choose p * p.factorial * q.factorial = (p+q).factorial by
      have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ p+q by omega)
      rwa [Nat.add_sub_cancel_left] at h)
  have hfactor (p : ℕ) :
      Real.sqrt (p.factorial : ℝ) * Real.sqrt ((p+q).choose p : ℝ) * Real.sqrt (q.factorial : ℝ) =
        Real.sqrt ((p+q).factorial : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
    rw [mul_comm (p.factorial : ℝ), hf]
  let p := s+(P.o+2)
  let n := s+(P.i+2)
  have hnum :
      Real.sqrt ((n.factorial : ℝ) * (p.factorial : ℝ)) *
        Real.sqrt ((p+q).choose p : ℝ) * Real.sqrt ((n+q).choose n : ℝ) *
        (q.factorial : ℝ) =
      Real.sqrt (((p+q).factorial : ℝ) * ((n+q).factorial : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      ← hfactor p, ← hfactor n]
    nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg q.factorial)]
    ring
  have hq : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  rw [trialDividedLadderFactor, hdegree, div_mul_eq_mul_div, div_mul_eq_mul_div, ← hnum]
  change _ = _ / ((s.factorial : ℝ) * q.factorial * r^7)
  rw [show (s.factorial : ℝ) * q.factorial * r^7 =
    ((s.factorial : ℝ) * r^7) * q.factorial by ring, mul_div_mul_right _ _ hq]

set_option maxRecDepth 8192 in
/-- Converting both occupations to the raw removal convention leaves
exactly the multiplicity of splitting the common list into the two fixed
spectator counts, together with the seven divisions by the scale. -/
theorem BandKernel.slice_raw_normalization (P : BandKernel c j) {r : ℝ} (hr : r ≠ 0)
    (s q : ℕ) :
    trialDividedLadderFactor r (P.o+2) (P.i+2) s *
        Real.sqrt (((s+(P.o+2)+q).choose (s+(P.o+2))) : ℝ) *
        Real.sqrt (((s+(P.i+2)+q).choose (s+(P.i+2))) : ℝ) =
      ((s+q).choose s : ℝ) *
        (Real.sqrt (((s+(P.o+2)+q).factorial : ℝ) / (s+q).factorial) *
          Real.sqrt (((s+(P.i+2)+q).factorial : ℝ) / (s+q).factorial)) / r^7 := by
  have hc : ((s+q).choose s : ℝ) * s.factorial * q.factorial = ((s+q).factorial : ℝ) := by
    exact_mod_cast (show (s+q).choose s * s.factorial * q.factorial = (s+q).factorial by
      have hn := Nat.choose_mul_factorial_mul_factorial (show s ≤ s+q by omega)
      rwa [Nat.add_sub_cancel_left] at hn)
  rw [P.slice_ladder_normalization, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _), div_mul_div_comm,
    ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  have hq : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have hsq : ((s+q).factorial : ℝ) ≠ 0 := by exact_mod_cast (s+q).factorial_ne_zero
  field_simp
  rw [← hc]
  ring

end QG.Scalar.Scattering.ParticleCalibration
