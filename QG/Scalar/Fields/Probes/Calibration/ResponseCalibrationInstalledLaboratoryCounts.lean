import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledGatedCounts
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularEnergyIntegral

/-! Transport the joint count pieces to the laboratory momentum measure. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation dilation_wave)
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private countBandNumber_eq_card from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCountResolution

theorem responseCalibration_carry_countPiece_wave {c : Constants} (x : Realized c)
    {j : ℕ} {r : ℝ} (hr : 0 < r) (n : Index j → ℕ) (m : ℕ) (v : x.H.E) :
    let Q := responseCalibrationCountPiece (fockCoordinates x.F) n
    x.F.wave m (carry (x.F.scaling r) Q v) =ᵐ[volume] fun k =>
      if (responseCalibrationJointCounts j).value m (r • k) = n then x.F.wave m v k else 0 := by
  intro Q
  let S := momentumDilation x r
  let A := responseCalibrationJointCounts j
  let u := carry (x.F.scaling r) Q v
  have hu : S u = Q (S v) := by
    dsimp only [S, u, momentumDilation]
    rw [carryApply, LinearIsometryEquiv.symm_apply_apply]
  let a : ℂ := ((r⁻¹ ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ m
  have ha : a ≠ 0 := pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hr) _).ne')
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell m)) hr.ne'
  change x.F.wave m u =ᵐ[volume] _
  filter_upwards [hm.ae (A.spectral_event (fockCoordinates x.F) {n}
      (measurableSet_singleton _) m (S v)),
    hm.ae (dilation_wave x hr m v), hm.ae (dilation_wave x hr m u)] with k hQ hv hu'
  simp only [mem_singleton_iff] at hQ
  change x.F.wave m (Q (S v)) (r • k) = _ at hQ
  change ∀ σ, x.F.wave m (S v) (r • k) σ = a • x.F.wave m v (r⁻¹ • (r • k)) σ at hv
  change ∀ σ, x.F.wave m (S u) (r • k) σ = a • x.F.wave m u (r⁻¹ • (r • k)) σ at hu'
  simp only [inv_smul_smul₀ hr.ne'] at hv hu'
  by_cases h : A.value m (r • k) = n
  · rw [ite_eq_left h] at hQ ⊢
    funext σ
    apply mul_left_cancel₀ ha
    change a • x.F.wave m u k σ = a • x.F.wave m v k σ
    rw [← hu' σ, ← hv σ, hu, hQ]
    rfl
  · rw [ite_eq_right h] at hQ ⊢
    funext σ
    apply mul_left_cancel₀ ha
    change a • x.F.wave m u k σ = a • (0 : Sector m) k σ
    rw [← hu' σ, hu, hQ]
    simp

/-- The count amplitude in divided coordinates is the original
laboratory annular amplitude evaluated on the same list. -/
theorem responseCalibration_countProfile_amplitude {j m : ℕ} (a : Index j) (d : ℕ)
    (k : Shell m) :
    responseCalibrationOriginalAmplitude a ((2 : ℝ)^d)
      ((responseCalibrationJointCounts j).value m (((2 : ℝ)^d) • k) a) =
        responseCalibrationAnnularAmplitude k (radius a) d := by
  unfold responseCalibrationAnnularAmplitude responseCalibrationOriginalAmplitude
  rw [countBandNumber_eq_card]
  rfl

/-- The diagonal price on the sharp, divided, gated pieces has precisely
the squared laboratory gate under the original sector Lebesgue measure. -/
theorem responseCalibration_gated_countPrice_hasSum {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (d : ℕ) {j : ℕ} (A : Finset (Index j → ℕ))
    (price : (Index j → ℕ) → ℝ) (v : x.H.E) :
    let r := (2 : ℝ)^d
    let J := responseCalibrationJointCounts j
    let ρ (m : ℕ) (k : Shell m) := ∑ i : Spins m, ‖x.F.wave m v k i‖^2
    let u (n : Index j → ℕ) := responseCalibrationCountPiece (fockCoordinates x.F) n
      (gated x W start cap d v)
    HasSum (fun m => ∫ k : Shell m,
      (if J.value m (r • k) ∈ A then price (J.value m (r • k)) else 0) *
        (gateValue c W start cap d k)^2 * ρ m k)
      (∑ n ∈ A, price n * ‖u n‖^2) := by
  intro r J ρ u
  let Q (n : Index j → ℕ) := responseCalibrationCountPiece (fockCoordinates x.F) n
  let w (n : Index j → ℕ) := carry (x.F.scaling r) (Q n) (gate x W start cap d v)
  have hw (n : Index j → ℕ) : w n = x.F.scaling r (u n) := by
    dsimp only [w, u, Q, gated]
    rw [carryApply]
  have hNorm (n : Index j → ℕ) : ‖w n‖ = ‖u n‖ := by rw [hw, LinearIsometryEquiv.norm_map]
  have hData (m : ℕ) (n : Index j → ℕ) : ∀ᵐ k ∂volume,
      (∑ i : Spins m, ‖x.F.wave m (w n) k i‖ ^ 2) =
        if J.value m (r • k) = n then (gateValue c W start cap d k)^2 * ρ m k else 0 := by
    have hr : 0 < r := by dsimp [r]; positivity
    filter_upwards [responseCalibration_carry_countPiece_wave x hr n m (gate x W start cap d v),
      gate_wave x W start cap d m v] with k hk hg
    change x.F.wave m (w n) k = (if J.value m (r • k) = n then _ else 0) at hk
    rw [hk, hg]
    by_cases h : J.value m (r • k) = n
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp only [ρ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [h]
  have hInt (m : ℕ) (n : Index j → ℕ) :
      Integrable (fun k => price n * ∑ i : Spins m, ‖x.F.wave m (w n) k i‖^2) volume :=
    (integrable_finsetSum _ fun i _ => ((x.F.valid m (w n)).1 i).integrable_norm_pow
      (by decide)).const_mul _
  have hAll (m : ℕ) := ae_all_iff.mpr (hData m)
  have hTerm (n : Index j → ℕ) : HasSum
      (fun m => price n * (sectorInner (x.F.wave m (w n)) (x.F.wave m (w n))).re)
      (price n * ‖u n‖^2) := by
    rw [← hNorm n]
    exact (fock_sector_diagonal_hasSum x.F (w n)).mul_left (price n)
  refine (hasSum_sum (s := A) fun n _ => hTerm n).congr_fun fun m => ?_
  simp only [sectorInner_diag_re, ← integral_const_mul]
  rw [← integral_finsetSum A (fun n _ => hInt m n)]
  apply integral_congr_ae
  symm
  filter_upwards [hAll m] with k hk
  simp only [hk, mul_ite, mul_zero]
  calc
    (∑ n ∈ A, if J.value m (r • k) = n then price n *
      ((gateValue c W start cap d k)^2 * ρ m k) else 0) =
        if J.value m (r • k) ∈ A then price (J.value m (r • k)) *
          ((gateValue c W start cap d k)^2 * ρ m k) else 0 := Finset.sum_ite_eq _ _ _
    _ = _ := by split <;> simp only [mul_assoc, zero_mul]

end QG.Scalar.Scattering.ParticleCalibration
