import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedScreenParseval

/-! The finite Bessel bound for the literally unit-weight screen probes. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson
open private cappedScreenRoot cappedScreenRoot_point root_pair from
  QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedScreenParseval
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private sqrtJointCap from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderWeight

set_option autoImplicit false

theorem stationCountProbe {ι : Type} (B : HilbertBasis ι ℂ QG.Scalar.Laboratory.dialScreen)
    (s : Finset ι) (t : ℝ) {g : Amp} (hg : Amplitude g) :
    (∑ i : ↥s, ‖pairAmp (t • QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i.val)) g‖^2) ≤
      (|t| * normAmp g)^2 := by
  have hWeight : QG.Scalar.Laboratory.oneDateCappedLadderWeight 0 1 g = g := by
    funext k i
    simp [QG.Scalar.Laboratory.oneDateCappedLadderWeight, weightAmp, sqrtJointCap]
  have hRoot : cappedScreenRoot 0 1 (dialScreenPoint g hg) = dialScreenPoint g hg := by
    rw [cappedScreenRoot_point]
    apply Subtype.ext
    change ampLp (QG.Scalar.Laboratory.oneDateCappedLadderWeight 0 1 g) = ampLp g
    rw [hWeight]
  let v : QG.Scalar.Laboratory.dialScreen := dialScreenPoint g hg
  have hPair (i : ι) : ⟪B i, v⟫_ℂ = pairAmp (QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)) g := by
    have h := root_pair 0 1 (B i) hg
    rw [hRoot] at h
    exact h
  have hCoeff (i : ι) :
      ‖pairAmp (t • QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)) g‖ ^ 2 =
        |t| ^ 2 * ‖⟪B i, v⟫_ℂ‖ ^ 2 := by
    have hScale : pairAmp (t • QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)) g =
        (t : ℂ) * ⟪B i, v⟫_ℂ := by
      change pairAmp ((t : ℂ) • QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)) g = _
      rw [pair_smul_left, Complex.conj_ofReal, ← hPair i]
    calc
      _ = ‖(t : ℂ) * ⟪B i, v⟫_ℂ‖ ^ 2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hScale
      _ = (‖(t : ℂ)‖ * ‖⟪B i, v⟫_ℂ‖) ^ 2 :=
        congrArg (fun r : ℝ => r ^ 2) (norm_mul (t : ℂ) ⟪B i, v⟫_ℂ)
      _ = (|t| * ‖⟪B i, v⟫_ℂ‖) ^ 2 :=
        congrArg (fun r : ℝ => (r * ‖⟪B i, v⟫_ℂ‖) ^ 2)
          ((Complex.norm_real t).trans (Real.norm_eq_abs t))
      _ = _ := mul_pow |t| ‖⟪B i, v⟫_ℂ‖ 2
  have hNorm : ‖v‖ = normAmp g := ampLp_norm hg
  have hSum : HasSum (fun i => ‖⟪B i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
    simpa [HilbertBasis.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (B.repr v)
  let q (i : ι) := ‖pairAmp (t • QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)) g‖ ^ 2
  change (∑ i : ↥s, q i.val) ≤ _
  calc
    _ = ∑ i ∈ s, q i := Finset.sum_coe_sort s q
    _ = |t| ^ 2 * ∑ i ∈ s, ‖⟪B i, v⟫_ℂ‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hCoeff i
    _ ≤ |t| ^ 2 * ‖v‖ ^ 2 := by
      rw [← hSum.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hSum.summable.sum_le_tsum s (fun i _ => sq_nonneg _))
        (sq_nonneg |t|)
    _ = _ := by rw [hNorm, mul_pow]

end QG.Scalar.Measurements.Stations
