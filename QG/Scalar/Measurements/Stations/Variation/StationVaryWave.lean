import QG.Scalar.Measurements.Stations.Variation.StationVaryPoint
import QG.Scalar.Measurements.Stations.Variation.StationVaryCut
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! Energy variation at the equator on a common closed conformal cone. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {b a B : ℝ} {d : ℕ}

private theorem varyControl (ha : a ≤ 0) {u v : ℝ × ℝ → ℝ}
    (h : StationWaveControl b a B d u v) : StationWaveControl b 0 B 0 u v := by
  constructor
  · intro p hs hb hx
    obtain ⟨hu,hv⟩ := h.regular p (ha.trans hs) hb hx
    exact ⟨hu.of_le (by simp),hv.of_le (by simp)⟩
  · intro p hs hb hx
    obtain ⟨hr,hl,hu,hj⟩ := h.bounds p (ha.trans hs) hb hx
    exact ⟨hr,hl,hu,fun j hje => hj j (by omega)⟩

/-- The second field is charged once with two angular powers times the
squared potential-variation scale. Both solutions use the same cut. -/
theorem stationVary_wave (hB : 1 ≤ B) :
    ∃ A > (0:ℝ), ∀ {a b δ : ℝ} {d : ℕ}, a ≤ 0 → 0 < b →
    ∀ {u v U V : ℝ × ℝ → ℝ},
      StationWaveControl b a B d u v → StationWaveControl b a B d U V →
    ∀ (m : ModeIndex) (Y Z : ℝ × ℝ → ℝ) (f g : ℕ → Profile),
      StationWaveField b a d (stationWavePotential id u v m) Y (fun i => f i m) →
      StationWaveField b a d (stationWavePotential id U V m) Z (fun i => g i m) →
      (ContDiff ℝ ∞ (f 0 m) ∧ HasCompactSupport (f 0 m) ∧ tsupport (f 0 m) ⊆ Ici B⁻¹) →
      (ContDiff ℝ ∞ (g 0 m) ∧ HasCompactSupport (g 0 m) ∧ tsupport (g 0 m) ⊆ Ici B⁻¹) →
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
        |stationWavePotential id u v m p - stationWavePotential id U V m p| ≤
          (1+(m.degree:ℝ))^2 * δ) →
      IntegrableOn (fun x => stationWaveDensity (stationWaveMass id u m) (Y-Z) (0,x))
        (Ioc 0 b) ∧
      0 ≤ stationWaveCut b 0 u m (Y-Z) 0 ∧
      stationWaveCut b 0 u m (Y-Z) 0 ≤ A * (stationCellTraceEnergy (f 0 - g 0) m +
        (1+(m.degree:ℝ))^2 * δ^2 * stationCellTraceEnergy (g 0) m) := by
  obtain ⟨C,hC,hPoint⟩ := stationVary_point hB
  obtain ⟨A,hA,hCut⟩ := stationVary_cut hB hC.le
  refine ⟨A,hA,?_⟩
  intro a b δ d ha hb u v U V h₁ h₂ m Y Z f g hY hZ hf hg hV
  have h := varyControl ha h₁
  have h' := varyControl ha h₂
  have hReg (p : ℝ × ℝ) (hs : 0 ≤ p.1) (hr : p.1+p.2 ≤ b) (hx : 0 < p.2) :
      ContDiffAt ℝ 2 Y p ∧ ContDiffAt ℝ 2 Z p :=
    ⟨(hY.regular p (ha.trans hs) hr hx).of_le (by simp),
      (hZ.regular p (ha.trans hs) hr hx).of_le (by simp)⟩
  refine hCut hb (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h h' m (Y-Z) Z
    (f 0 - g 0) (g 0) ?_ ?_ ?_ ?_ hg ?_
  · intro p hs hr hx
    obtain ⟨hy,hz⟩ := hReg p hs hr hx
    exact ⟨hy.sub hz,hz⟩
  · intro s hs
    have hy := hY.axis s ⟨ha.trans hs.1,hs.2⟩ 0 (Nat.zero_le _)
    have hz := hZ.axis s ⟨ha.trans hs.1,hs.2⟩ 0 (Nat.zero_le _)
    rw [stationWaveTime_zero] at hy hz
    exact ⟨⟨hy.1.sub hz.1,by rw [Pi.sub_apply,hy.2,hz.2,sub_zero]⟩,hz⟩
  · intro x hx
    have ht : x ∈ Ioc 0 (b-a) := ⟨hx.1,hx.2.trans (by linarith)⟩
    have hy := hY.trace x ht 0 (Nat.zero_le _)
    have hz := hZ.trace x ht 0 (Nat.zero_le _)
    rw [stationWaveTime_zero] at hy hz
    exact ⟨congrArg₂ (· - ·) hy hz,hz⟩
  · exact ⟨hf.1.sub hg.1,hf.2.1.sub hg.2.1,
      (tsupport_sub _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  · intro E F p hs hr hx
    obtain ⟨hy,hz⟩ := hReg p hs hr hx
    have he := hY.equation p (ha.trans hs) hr hx 0 (Nat.zero_le _)
    have he' := hZ.equation p (ha.trans hs) hr hx 0 (Nat.zero_le _)
    rw [stationWaveTime_zero] at he he'
    exact hPoint h h' m Y Z p hs hr hx hy hz he he' (hV p hs hr hx)

end QG.Scalar.Measurements.Stations
