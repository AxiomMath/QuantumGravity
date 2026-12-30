import QG.Scalar.Fields.Flight.Grazing.FlightGrazingDifference

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

set_option autoImplicit false

theorem flight_frame_squeeze (c : Constants) {lam lam' : ℝ}
    (hl : 0 < lam) (hl' : 0 < lam') (v σ κ : ℝ) (u : Amp) :
    let r := Real.sqrt lam / Real.sqrt lam'
    let a := (r+r⁻¹)/2
    let b := (r-r⁻¹)/2
    let q := (v*lam'/lam + v/lam'*lam)/2 - σ
    let d := (v*lam'/lam - v/lam'*lam)/2
    toEnergy c (ordinaryPacket lam u) =
      a • toEnergy c (ordinaryPacket lam' u) + b • toEnergy c (ordinaryPacket lam' (realMate u)) ∧
    flightGrazingFrozen c κ lam q d u =
      a • flightGrazingFrozen c κ lam' (v-σ) 0 u +
        b • flightGrazingFrozen c κ lam' (v+σ) 0 (realMate u) := by
  intro r a b q d
  let s := Real.sqrt lam
  let t := Real.sqrt lam'
  let A := (s + s⁻¹) / 2
  let B := (s - s⁻¹) / 2
  let A' := (t + t⁻¹) / 2
  let B' := (t - t⁻¹) / 2
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  have ht : Real.sqrt lam' ≠ 0 := (Real.sqrt_pos.mpr hl').ne'
  have hA : A = a * A' + b * B' := by
    dsimp only [A, A', B', a, b, r, s, t]
    field_simp [hs, ht]
    ring
  have hB : B = a * B' + b * A' := by
    dsimp only [B, A', B', a, b, r, s, t]
    field_simp [hs, ht]
    ring
  have hRatio : r ^ 2 = lam / lam' := by
    change (s / t) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hl'.le]
  have hInvRatio : (r⁻¹) ^ 2 = lam' / lam := by
    change ((s / t)⁻¹) ^ 2 = _
    rw [inv_div, div_pow, Real.sq_sqrt hl'.le, Real.sq_sqrt hl.le]
  have hq : q = (v * (r⁻¹) ^ 2 + v * r ^ 2) / 2 - σ := by
    rw [hRatio, hInvRatio]
    dsimp only [q]
    ring
  have hd : d = (v * (r⁻¹) ^ 2 - v * r ^ 2) / 2 := by
    rw [hRatio, hInvRatio]
    dsimp only [d]
    ring
  have hRateA : A * q + B * d = a * A' * (v - σ) - b * B' * (v + σ) := by
    rw [hq, hd]
    dsimp only [A, B, A', B', a, b, r, s, t]
    field_simp [hs, ht]
    ring
  have hRateB : A * d + B * q = a * B' * (v - σ) - b * A' * (v + σ) := by
    rw [hq, hd]
    dsimp only [A, B, A', B', a, b, r, s, t]
    field_simp [hs, ht]
    ring
  have hPacket : ordinaryPacket lam u =
      a • ordinaryPacket lam' u + b • ordinaryPacket lam' (realMate u) := by
    change A • u + B • realMate u =
      a • (A' • u + B' • realMate u) + b • (A' • realMate u + B' • realMate (realMate u))
    rw [mate_involutive, hA, hB]
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hFrozen : ordinaryPacket lam (frozenRate q d u) =
      a • ordinaryPacket lam' (frozenRate (v - σ) 0 u) +
      b • ordinaryPacket lam' (frozenRate (v + σ) 0 (realMate u)) := by
    have h₁ := congrArg (fun w : ℝ => (w : ℂ)) hRateA
    have h₂ := congrArg (fun w : ℝ => (w : ℂ)) hRateB
    push_cast at h₁ h₂
    funext k i
    simp only [ordinaryPacket, frozenRate, realMate, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_conj, neg_neg, Complex.ofReal_zero, Complex.ofReal_add,
      Complex.ofReal_sub, zero_mul, add_zero]
    linear_combination (-Complex.I * u k i) * h₁ + (Complex.I * conj (u (-k) i)) * h₂
  constructor
  · rw [hPacket]
    funext k i
    simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  · unfold flightGrazingFrozen
    rw [hFrozen]
    funext k i
    simp only [toAmp, weightedAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring

end QG.Scalar.Fields
