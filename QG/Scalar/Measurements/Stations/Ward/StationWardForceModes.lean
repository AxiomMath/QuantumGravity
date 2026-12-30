import QG.Scalar.Measurements.Stations.Ward.StationWardModes
import QG.Scalar.Measurements.Stations.Ward.StationWardAdvanced
import QG.Scalar.Measurements.Stations.Ward.StationWardForceResidual

/-! Uniform residual estimates for the forced tests on the registered cone. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem stationWardForceModes {N M : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∃ L ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a b τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ u v H),
    C.Bounds M → StationWaveControl b 0 N 0 u v →
    ∀ {h : ℝ} {f : ModeIndex → QuotientPoint → ℝ} (Y : StationWardAdvanced C h f),
    ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
    (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
      let W := stationCapMass u (order true j)
      (stationWaveResidual W (Y.scalar j) q)^2 ≤
        L * stationWaveDensity W (Y.scalar j) q + 2 * (f j q)^2) ∧
    (∀ m : StationPolarIndex, let W := stationCapMass u m.1.val
      (∑ i, (stationWaveResidual W (fun z => Y.polar m z i) q)^2) ≤
        L * (∑ i, stationWaveDensity W (fun z => Y.polar m z i) q) +
          2 * ∑ i, (f (seedMasterHighPair m.1.property m.2 i) q)^2) := by
  have hM : 1 ≤ M := hN.trans hNM
  obtain ⟨_, _, hMass⟩ := stationCapResidual hN hM
  obtain ⟨K, hK, hPolar⟩ := stationWardForceResidual hM
  let L := max (2 * (M+1)^2) K
  refine ⟨L, hK.trans (le_max_right _ _), ?_⟩
  intro c x e χ hχ a b τ p θ D B u v H C hBounds hControl h f Y q ht hq hx
  have hMassOne (n : ℕ) : 1 ≤ stationCapMass u n q := (hMass hControl n q ht hq hx).2.1
  have hValue {W : QuotientPoint → ℝ} (hW : 1 ≤ W q) (Z : QuotientPoint → ℝ) :
      (Z q)^2 ≤ stationWaveDensity W Z q := by
    calc
      _ ≤ W q * (Z q)^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (sq_nonneg (Z q))
      _ ≤ _ := by
        unfold stationWaveDensity
        exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor
  · intro j hj
    let n := order true j
    let W := stationCapMass u n
    let V := stationScalarPotential C.P (D.bondi θ b) u v j
    let principal := (n:ℝ)*(n+1)*(1+q.2^2*u q)/q.2^2
    change (stationWaveResidual W (Y.scalar j) q)^2 ≤
      L * stationWaveDensity W (Y.scalar j) q + 2 * (f j q)^2
    have hV : |V q - principal| ≤ M := by
      by_cases ho : j.type = .odd
      · have hDegree : 2 ≤ j.degree := j.high (by rw [ho]; decide)
        have h₀ : j.degree ≠ 0 := by omega
        have h₁ : j.degree ≠ 1 := by omega
        have hOrder : n = j.degree := by simp [n, order, h₀, h₁]
        have hv : |v q| ≤ N := by
          simpa only [stationWaveTime_zero] using
            ((hControl.bounds q ht hq hx.le).2.2.2 0 (by omega)).2
        simpa only [V, principal, stationScalarPotential, ite_eq_left ho, stationWavePotential,
          id_eq, hOrder, angular, add_sub_cancel_left] using hv.trans hNM
      · simpa only [V, principal, stationScalarPotential, ite_eq_right ho, n] using
          hBounds.low q ht hq hx j (hj.resolve_left ho)
    have hGap : |W q - V q| ≤ M+1 := by
      change |1 + principal - V q| ≤ M+1
      rw [add_sub_assoc]
      calc
        _ ≤ |1| + |principal - V q| := abs_add_le _ _
        _ = |V q - principal| + 1 := by rw [abs_one, abs_sub_comm, add_comm]
        _ ≤ _ := add_le_add hV le_rfl
    have hEq : stationWaveResidual V (Y.scalar j) q = f j q :=
      ((Y.ordinary j hj).1 q ht hq hx).2
    have hShift : stationWaveResidual W (Y.scalar j) q =
        stationWaveResidual V (Y.scalar j) q + (W q - V q) * Y.scalar j q := by
      unfold stationWaveResidual
      ring
    have hValueBound := hValue (hMassOne n) (Y.scalar j)
    have hDensityNonneg : 0 ≤ stationWaveDensity W (Y.scalar j) q :=
      (sq_nonneg _).trans hValueBound
    have hCorrection : ((W q - V q) * Y.scalar j q)^2 ≤
        (M+1)^2 * stationWaveDensity W (Y.scalar j) q := by
      rw [mul_pow]
      exact mul_le_mul (sq_le_sq.mpr (hGap.trans (le_abs_self _))) hValueBound
        (sq_nonneg _) (sq_nonneg _)
    rw [hShift, hEq]
    calc
      _ ≤ 2 * ((W q - V q) * Y.scalar j q)^2 + 2 * (f j q)^2 := by
        nlinarith only [sq_nonneg (f j q - (W q - V q) * Y.scalar j q)]
      _ ≤ 2 * ((M+1)^2 * stationWaveDensity W (Y.scalar j) q) + 2 * (f j q)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hCorrection two_pos.le) le_rfl
      _ = (2 * (M+1)^2) * stationWaveDensity W (Y.scalar j) q + 2 * (f j q)^2 := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hDensityNonneg) le_rfl
  · intro m
    let W := stationCapMass u m.1.val
    let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
    let V := stationPolarPotential C.P (D.bondi θ b) m.eigen
    change (∑ i, (stationWaveResidual W (fun z => Y.polar m z i) q)^2) ≤
      L * (∑ i, stationWaveDensity W (fun z => Y.polar m z i) q) +
        2 * ∑ i, (f (seedMasterHighPair m.1.property m.2 i) q)^2
    obtain ⟨hA, hV⟩ := hBounds.high q ht hq hx m.eigen m.six
    have hEigen : 1 ≤ m.eigen := (by norm_num : (1:ℝ) ≤ 6).trans m.six
    have hConnection : ‖A q‖ ≤ M := hA.trans (div_le_self (zero_le_one.trans hM) hEigen)
    have hPrincipal : W q - 1 = m.eigen * (1+q.2^2*u q)/q.2^2 := by
      simp only [W, stationCapMass, StationPolarIndex.eigen, add_sub_cancel_left]
    have hPotential : ‖V q - (W q - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M := by
      rw [hPrincipal]
      exact hV
    obtain ⟨hReg, hEq⟩ := (Y.coupled m).1 q ht hq hx
    have hOne : 1 ≤ W q := hMassOne m.1.val
    have hDensityNonneg : 0 ≤ ∑ i, stationWaveDensity W (fun z => Y.polar m z i) q :=
      Finset.sum_nonneg fun i _ => (sq_nonneg _).trans (hValue hOne (fun z => Y.polar m z i))
    exact (hPolar W A V (Y.polar m) q _ hReg hEq hOne hConnection hPotential).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hDensityNonneg) le_rfl)

end QG.Scalar.Measurements.Stations
