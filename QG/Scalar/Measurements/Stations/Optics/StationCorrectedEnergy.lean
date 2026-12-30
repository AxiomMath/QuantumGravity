import QG.Scalar.Measurements.Stations.Pulses.StationCorrectedSynthesis
import QG.Scalar.Geometry.Flow.WordNorm

/-! The corrected columns retain the upper and lower battery energy tests. -/

noncomputable section

open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1200000

open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-- The coefficient of one installed column gives the diagonal upper
energy test used by both calibrated batteries. -/
theorem stationCorrectedEnergy (c : Constants) {ι : Type} [Fintype ι]
    {b L ε m M R ω : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hω : 0 ≤ ω)
    (hM : 0 ≤ M) (hR : M*(2*m)^2 ≤ R^2)
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hε : ε ≤ 1) (hS : ∀ j, SmoothEnergy (toEnergy c (dilate L⁻¹ (raw j))))
    (h₀ : stationSynthesisBound (fun j => dilate L⁻¹ (raw j)) m)
    (hG : ∀ a : AxisIndex ι → ℝ, let q := toEnergy c (∑ j, a j • dilate L⁻¹ (raw j))
      ∀ n : ℕ, n ≤ 3 → xNorm n q ≤ m*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) :
    ∀ i, let q := toEnergy c (dilate L⁻¹ (installed i))
      M * (normAmp q * xNorm 1 q) ≤ (R*ω)^2 := by
  intro i q
  have hAxis := (stationCorrected_synthesisGraph c hL hm hω h hε hS h₀ hG).2.2.2
    (fun j => if j = i then 1 else 0) 0 (by decide)
  have hProduct : normAmp q * xNorm 1 q ≤ (2*m*ω)^2 := by
    simpa [q, ite_smul, ite_pow, Dirichlet.xNorm_zero_eq_normAmp] using hAxis
  calc
    _ ≤ M*(2*m*ω)^2 := mul_le_mul_of_nonneg_left hProduct hM
    _ = (M*(2*m)^2)*ω^2 := by ring
    _ ≤ R^2*ω^2 := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
    _ = _ := by ring

/-- Undoing the dilation multiplies the comoving half-energy amplitude by
√(ℏ/b). The dilation itself preserves the amplitude norm. -/
private theorem stationIdealEnergy_dilate (c : Constants) {b L : ℝ} (hb : 0 < b)
    (hL : 0 < L) (u : Amp) :
    let f := weightedAmp u (fun p => Real.sqrt (b*L*‖p‖))
    toEnergy c (dilate L⁻¹ u) = Real.sqrt (c.hbar/b) • dilate L⁻¹ f := by
  intro f
  funext k i
  change Real.sqrt (c.hbar * ‖k‖) •
      (((L⁻¹) ^ (3/2 : ℝ) : ℝ) * u (L⁻¹ • k) i) =
    Real.sqrt (c.hbar/b) •
      (((L⁻¹) ^ (3/2 : ℝ) : ℝ) * (Real.sqrt (b*L*‖L⁻¹ • k‖) • u (L⁻¹ • k) i))
  have hw : b*L*(L⁻¹*‖k‖) = b*‖k‖ := by field_simp
  have hScale : (c.hbar/b)*(b*‖k‖) = c.hbar*‖k‖ := by field_simp
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, hw,
    ← hScale, Real.sqrt_mul (div_nonneg c.quantum.le hb.le)]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The charged half-energy error leaves at least half the ideal lower
amplitude bound, giving the writer's lower energy test. -/
theorem stationCorrectedEnergy_lower (c : Constants) {ι : Type} [Fintype ι]
    {b L ε κ : ℝ} {N : ℕ} (hb : 0 < b) (hL : 0 < L) (hκ : 0 < κ)
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hε : ε^2 ≤ κ*N)
    (hLow : ∀ i, let f := weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))
      Amplitude f ∧ 4*κ*N ≤ normAmp f^2) :
    ∀ i, let q := toEnergy c (dilate L⁻¹ (installed i))
      c.hbar*κ*((N:ℝ)/b) ≤ normAmp q ^ 2 := by
  intro i q
  let p := toEnergy c (dilate L⁻¹ (ideal i))
  let f := weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))
  let s := Real.sqrt (c.hbar/b)
  let r := Real.sqrt (κ*N)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hκN : 0 ≤ κ*(N:ℝ) := by positivity
  have hIdeal : Amplitude f ∧ 4*κ*N ≤ normAmp f^2 := hLow i
  obtain ⟨hf, hFloor⟩ := hIdeal
  have hF : 2*r ≤ normAmp f := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2*r) (Real.sqrt_nonneg _)).mp
    calc
      (2*r)^2 = 4*κ*N := by
        rw [mul_pow, show r^2 = κ*N from Real.sq_sqrt hκN]
        ring
      _ ≤ _ := hFloor
  have hDilation : p = s • dilate L⁻¹ f := stationIdealEnergy_dilate c hb hL (ideal i)
  have hfDilated := dilate_valid (inv_pos.mpr hL) hf
  have hp : Amplitude p := hDilation.symm ▸ QG.Scalar.Fields.line_valid hfDilated s
  have hPNorm : normAmp p = s * normAmp f := by
    rw [hDilation, normAmp_real_smul _ hfDilated, abs_of_nonneg hs]
    simp only [normAmp, dilate_pair (inv_pos.mpr hL)]
  obtain ⟨hDiff, hError⟩ := stationAxisError_energy c hb hL (h.2.1 i).2.2.2
  change Amplitude (q-p) at hDiff
  change normAmp (q-p) ≤ s*ε at hError
  have hq : Amplitude q := by
    simpa only [sub_add_cancel] using amplitude_add hDiff hp
  have hTri : normAmp p ≤ normAmp q + normAmp (q-p) := by
    have hNorm := norm_sub_le (ampLp q) (ampLp (q-p))
    rw [← ampLp_sub hq hDiff, sub_sub_cancel, ampLp_norm hp, ampLp_norm hq,
      ampLp_norm hDiff] at hNorm
    exact hNorm
  have hErrorBound : normAmp (q-p) ≤ s*r :=
    hError.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hε) hs)
  have hLower : s*r ≤ normAmp q := by
    have hIdeal := mul_le_mul_of_nonneg_left hF hs
    linarith only [hIdeal, hPNorm, hTri, hErrorBound]
  calc
    _ = (s*r)^2 := by
      rw [mul_pow, show s^2 = c.hbar/b from Real.sq_sqrt (div_nonneg c.quantum.le hb.le),
        show r^2 = κ*N from Real.sq_sqrt hκN]
      ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hs hr) hLower 2

end QG.Scalar.Measurements.Stations
