import QG.Scalar.Measurements.Stations.Variation.StationLiftAnnulus
import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import QG.Scalar.Measurements.Stations.Rays.StationScalarSolve

/-! The scalar reference forward field with arbitrary smooth data at the rim. -/

noncomputable section

open Filter Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- Solve the forward problem up to the full reference cap for data vanishing near the axis. -/
theorem stationCapForward (n : ℕ) {b : ℝ} (hb : 0 < b)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {q V : ℝ × ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q Ω)
    (heq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      V p = (n:ℝ)*(n+1)/p.2^2 + q p)
    {f v : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hs : ∃ e > (0:ℝ), ∀ x < e, f x = 0 ∧ v x = 0) :
    ∃ Y : ℝ × ℝ → ℝ, StationWaveField b 0 0 V Y (fun _ r => Y (b-r,r)) ∧
      ∀ x ∈ Ioc 0 b, Y (0,x) = f x ∧ stationWaveTime Y 1 (0,x) = v x := by
  obtain ⟨e, he, hOff⟩ := hs
  obtain ⟨χ, _, _, _, hχ, hExtend⟩ := stationWavePatch ho hΩ
  let qExt (p : ℝ × ℝ) := χ p * q p
  have hqExt : ContDiff ℝ ∞ qExt := (hExtend q hq).1
  let bExt := b+1
  have hbExt : b < bExt := by dsimp [bExt]; linarith
  have hbExtPos := hb.trans hbExt
  have hCone : StationWaveCone 0 bExt bExt id 0 qExt := by
    refine ⟨hbExtPos, strictMono_id.strictMonoOn _, fun _ _ => contDiff_id.contDiffAt,
      rfl, by simp, ?_⟩
    exact ⟨univ, isOpen_univ, fun _ _ _ _ => mem_univ _,
      contDiff_const.contDiffOn, hqExt.contDiffOn⟩
  have hSubset : Icc (0:ℝ) b ⊆ Ioo (-1) (b+1/2) := by
    intro x hx
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  obtain ⟨η, hη, _, hηSupp, hηOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_Ioo isClosed_Icc hSubset
  have hSupport {F : ℝ → ℝ} (hF : ∀ x < e, F x = 0) :
      tsupport (fun x => η x * F x) ⊆ Ioo 0 bExt := by
    have hBound : tsupport (fun x => η x * F x) ⊆ Icc e (b+1/2) := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      change η x * F x ≠ 0 at hx
      have hηx : x ∈ Function.support η := fun h => hx (by rw [h, zero_mul])
      rw [hηSupp] at hηx
      exact ⟨le_of_not_gt fun h => hx (by rw [hF x h, mul_zero]), hηx.2.le⟩
    intro x hx
    exact ⟨he.trans_le (hBound hx).1, by dsimp [bExt]; linarith only [(hBound hx).2]⟩
  let m : ModeIndex := ⟨.scalar, n, ⟨0, by omega⟩, by simp⟩
  obtain ⟨Y, hY, _, hData⟩ := hCone.annulus hbExtPos m (hη.mul hf)
    (hSupport fun x hx => (hOff x hx).1) (hη.mul hv) (hSupport fun x hx => (hOff x hx).2)
  refine ⟨Y, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp hbp hr
    exact hY.regular p hp (hbp.trans hbExt.le) hr
  · intro p hp hbp hr i hi
    have hEq : V p = stationWavePotential id 0 qExt m p := by
      rw [heq p hp hbp hr]
      simp [stationWavePotential, angular, m, qExt, (hχ p hp hbp hr.le).eq_of_nhds]
    simpa only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero, stationWaveResidual, hEq] using
      hY.equation p hp (hbp.trans hbExt.le) hr i hi
  · intro s hs i hi
    exact hY.axis s ⟨hs.1, hs.2.trans hbExt.le⟩ i hi
  · intro r _ i hi
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero]
  · intro x hx
    have hOne : η x = 1 := (hηOne x).mp (Ioc_subset_Icc_self hx)
    simpa only [hOne, one_mul] using hData x ⟨hx.1, hx.2.trans hbExt.le⟩

end QG.Scalar.Measurements.Stations
