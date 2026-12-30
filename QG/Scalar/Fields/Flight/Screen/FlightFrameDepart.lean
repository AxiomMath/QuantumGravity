import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.DifferenceProof (normCongr)
open private grazingEnergyFlight_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

set_option autoImplicit false
set_option maxHeartbeats 1300000

open QG.Scalar.Geometry.Dirichlet

theorem flight_frame_depart {c : Constants} (F : EinsteinFlow c) {d A δ τ : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hτ : 0 < τ) (hStrip : 4*τ < F.time/δ) :
    ∃ J ≥ (1:ℝ), ∀ {z f : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
    (∀ s, |s| ≤ τ → xNorm 6 (F.flow z s) ≤ δ) → SmoothEnergy f →
    ∀ {D t ε : ℝ}, D ≤ τ → |t| < D → 0 ≤ ε →
    ∀ {v force : ℝ → Amp}, (∀ s, |s| < D → SmoothEnergy (v s)) →
    (∀ s, |s| < D → SmoothEnergy (force s)) →
    (∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (force s)) s) →
    normAmp (v 0 - f) ≤ ε → (∀ s ∈ uIcc 0 t, normAmp (force s) ≤ ε) →
    ∀ {a : Amp}, Amplitude a → normAmp (v t - a) ≤ ε →
      normAmp (F.tangent z f t - a) ≤ J * ε := by

  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hA : 0 ≤ A := zero_le_one.trans W.bound
  let J := A + C * (A * τ) + 1
  refine ⟨J, le_add_of_nonneg_left (by positivity), ?_⟩
  intro z f hz hb hFlow hf D t ε hD ht hε v force hv hForce hDer hInitial hRes a ha hFit
  have hStrip' := (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 4)).trans_lt hStrip
  have hTime : |t| ≤ τ := ht.le.trans hD
  have hFull : |t| < F.time / δ := by linarith only [hStrip', ht, abs_nonneg t]
  have hFlow' (s : ℝ) (hs : |s| ≤ D) := hFlow s (hs.trans hD)
  have hZero : |(0 : ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg t).trans_lt ht)
  have hZeroFull : |(0 : ℝ)| ≤ F.time / δ :=
    (abs_zero.le.trans (abs_nonneg t)).trans hFull.le
  have hSeg : uIcc 0 t ⊆ Ioo (-D) D :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp hZero) (abs_lt.mp ht)
  have hSegAbs (s : ℝ) (hs : s ∈ uIcc 0 t) : |s| < D := abs_lt.mpr (hSeg hs)
  have hv₀ := hv 0 hZero
  have hbase := W.interval hδ hz hb
  let g := F.tangent z (v 0) t
  let u := F.tangent z f t
  have hg := (hbase.equation (v 0) hv₀ t hFull.le).1
  have hu := (hbase.equation f hf t hFull.le).1
  have hLin : F.tangent z (v 0 - f) t =ᵐ[volume] g - u := by
    simpa only [g, u, neg_smul, one_smul, neg_add_eq_sub] using hbase.linear hFull hf hv₀ (-1)
  have hInit : normAmp (g-u) ≤ A * ε := by
    rw [← normCongr hLin]
    exact (hbase.bound _ (fun m => x_sub (hv₀ m) (hf m)) t hFull.le).trans
      (mul_le_mul_of_nonneg_left hInitial hA)

  let p (s : ℝ) := coordinates 0 (F.tangent (F.flow z s) (v s) (t-s))
  let p' (s : ℝ) := coordinates 0 (F.tangent (F.flow z s) (force s) (t-s))
  have hp (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivWithinAt p (p' s) (uIcc 0 t) s :=
    (W.departure_derivative hδ hz hb hStrip' hFlow' ht hv hDer (hSegAbs s hs)
      (hForce s (hSegAbs s hs)) 0).hasDerivWithinAt
  have hp' (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖p' s‖ ≤ A * ε := by
    have hs' := hSegAbs s hs
    have H := W.at_date hδ hz hb hStrip' hFlow' hs'.le
    have hst : |t-s| ≤ F.time / δ := by
      linarith only [abs_sub t s, hs', ht, hStrip', abs_nonneg t]
    have hB := hForce s hs'
    refine (coordinates_norm_le_xNorm ((H.equation _ hB _ hst).1 0)).trans ?_
    rw [xNorm_zero_eq_normAmp]
    exact (H.bound _ hB _ hst).trans (mul_le_mul_of_nonneg_left (hRes s hs) hA)
  have hMove : ‖p t - p 0‖ ≤ A * ε * |t| := by
    simpa only [sub_zero, Real.norm_eq_abs] using
      (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        hp hp' left_mem_uIcc right_mem_uIcc

  have Ht := W.at_date hδ hz hb hStrip' hFlow' ht.le
  have H₀ := W.at_date hδ hz hb hStrip' hFlow' hZero.le
  have hEnd : p t = coordinates 0 (v t) := by
    dsimp only [p]
    rw [sub_self]
    exact Canonical.SmallBranch.coordinates_congr
      ((Ht.equation _ (hv t ht) 0 hZeroFull).1 0) (hv t ht 0) (Ht.initial _ (hv t ht))
  have he₀ := hbase.compose H₀ (a := 0) (b := t) (by simpa only [abs_zero, zero_add] using hFull.le)
    hFull.le EventuallyEq.rfl hv₀ (hbase.initial _ hv₀) hv₀
  rw [zero_add] at he₀
  have hStart : p 0 = coordinates 0 g := by
    dsimp only [p]
    rw [sub_zero]
    exact Canonical.SmallBranch.coordinates_congr
      ((H₀.equation _ hv₀ t hFull.le).1 0) (hg 0) he₀.symm
  have hDepart : normAmp (v t-g) ≤ C * (A * ε * τ) := by
    rw [← xNorm_zero_eq_normAmp]
    refine (xNorm_le_coordinates (x_sub (hv t ht 0) (hg 0))).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    rw [coordinates_sub (hv t ht 0) (hg 0), ← hEnd, ← hStart]
    exact hMove.trans (mul_le_mul_of_nonneg_left hTime (mul_nonneg hA hε))

  have hgA := X_zero_iff.mp (hg 0)
  have huA := X_zero_iff.mp (hu 0)
  have hvA := X_zero_iff.mp (hv t ht 0)
  rw [← ampLp_norm (amplitude_sub hgA huA), ampLp_sub hgA huA,
    norm_sub_rev (ampLp g) (ampLp u)] at hInit
  rw [← ampLp_norm (amplitude_sub hvA hgA), ampLp_sub hvA hgA,
    norm_sub_rev (ampLp (v t)) (ampLp g)] at hDepart
  rw [← ampLp_norm (amplitude_sub hvA ha), ampLp_sub hvA ha] at hFit
  change normAmp (u-a) ≤ J * ε
  rw [← ampLp_norm (amplitude_sub huA ha), ampLp_sub huA ha]
  calc
    _ ≤ ‖ampLp u - ampLp g‖ + ‖ampLp g - ampLp a‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A * ε + (C * (A * ε * τ) + ε) := add_le_add hInit
      ((norm_sub_le_norm_sub_add_norm_sub (ampLp g) (ampLp (v t)) (ampLp a)).trans
        (add_le_add hDepart hFit))
    _ = _ := by dsimp only [J]; ring

end QG.Scalar.Fields
