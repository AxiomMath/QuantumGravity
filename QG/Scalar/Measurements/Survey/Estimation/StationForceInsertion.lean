import QG.Scalar.Fields.Operators.Translate
import QG.Scalar.Measurements.Stations.Pulses.StationMomentOrdinary
import QG.Scalar.Measurements.Survey.Estimation.StationForceCount
import QG.Scalar.Measurements.Survey.Estimation.StationForceLow
import QG.Scalar.Measurements.Survey.Estimation.StationForceShift

/-! The linear insertion on a displaced vacuum and the error from changing its label. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Canonical.PilotSettings
open QG.Scalar.Scattering
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

open QG.Scalar.Fields QG.Spectral
open private momentSumGraph from QG.Scalar.Measurements.Stations.Pulses.StationMomentOrdinary

private theorem forceShiftAbs {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    |2 * (pairAmp f g).im| ≤ 2 * normAmp f * normAmp g := by
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_im_le_norm _).trans (pair_bound hf hg)) (by norm_num)

theorem stationForceInsertion (A : ℝ) (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (V : Unitary x.H x.H) (g : AxisIndex ι → Amp) (f : Amp), Amplitude f →
    (∀ j, Amplitude (g j)) →
    (∀ j (t : ℝ) v, w.W (t • axis T j) (V v) = V (x.F.D (t • g j) v)) →
    ∀ (u : ι → Bool → ℝ) (r : Amp), Amplitude r →
    let b := ∑ j, u j.1 j.2 • g j
    normAmp b ≤ A → ∀ z, Graph (w.freeΦ r).operator (F.displacement f F.vac) z →
    ∃ y ∈ orderedLow F 1, ‖y‖ ≤ C*(1+normAmp f) ∧
      ‖z - F.displacement f y‖ ≤ C*(1+normAmp f)*normAmp (r-b) ∧
      ∀ n a, ⟪T.V n a,V (F.displacement f y)⟫_ℂ =
        ⟪ladder T u n a,V (F.displacement f F.vac)⟫_ℂ := by
  obtain ⟨C₀, hC₀, low₀⟩ := stationForceLow 0
  obtain ⟨_, _, low₁⟩ := stationForceLow 1
  let D := C₀+2
  let C := D*(1+A)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDC : D ≤ C := by
    dsimp only [C]
    exact le_mul_of_one_le_right hD (by linarith)
  refine ⟨C, hD.trans hDC, ?_⟩
  intro c x w ι _ T F hF V g f hf hg hV u r hr b hb z hz
  have hDisp : x.F.D = F.displacement := by rw [hF]; rfl
  have hStone {q : Amp} (hq : Amplitude q) :
      Stone (w.freeΦ q) (fun t : ℝ => F.displacement (t • q)) := by
    rw [← hDisp]
    exact w.ordinary q hq
  have hShift {q : Amp} (hq : Amplitude q) {v e : x.H.E}
      (he : Graph (w.freeΦ q).operator v e) :
      Graph (w.freeΦ q).operator (F.displacement f v)
        (F.displacement f (e + (2 * (pairAmp f q).im : ℝ) • v)) :=
    weyl_graph (fun ha hb v => F.displacement_mul ha hb v) F.displacement_zero
      (hStone hq) hq hf he
  have hVac {q : Amp} (hq : Amplitude q) : ∃ y ∈ orderedLow F 1,
      Graph (w.freeΦ q).operator (F.displacement f F.vac) (F.displacement f y) ∧
      ‖y‖ ≤ D*(1+normAmp f)*normAmp q := by
    obtain ⟨e, he, heLow, heNorm⟩ := low₀ F hq (hStone hq) F.vac (orderedLow_vac F)
    let s := 2 * (pairAmp f q).im
    have hLow := orderedLow_mono F (Nat.zero_le 1) (orderedLow_vac F)
    refine ⟨e + s • F.vac, Submodule.add_mem _ heLow ?_, hShift hq he, ?_⟩
    · rw [← Complex.coe_smul]
      exact Submodule.smul_mem _ _ hLow
    have hn : 0 ≤ normAmp q := Real.sqrt_nonneg _
    have hn' : 0 ≤ normAmp f := Real.sqrt_nonneg _
    calc
      ‖e+s • F.vac‖ ≤ ‖e‖+‖s • F.vac‖ := norm_add_le _ _
      _ ≤ C₀ * normAmp q + 2 * normAmp f * normAmp q := by
        rw [norm_smul, Real.norm_eq_abs, F.vac_norm, mul_one]
        rw [F.vac_norm, mul_one] at heNorm
        exact add_le_add heNorm (forceShiftAbs hf hq)
      _ ≤ D*(1+normAmp f)*normAmp q := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ hn
        dsimp only [D]
        nlinarith [mul_nonneg hC₀ hn']
  let v := F.displacement f F.vac
  let U := unitaryOp V
  choose e he heLow _ using fun j => low₀ F (hg j) (hStone (hg j)) F.vac (orderedLow_vac F)
  let l (j : AxisIndex ι) := e j + (2*(pairAmp f (g j)).im : ℝ) • F.vac
  have hl (j : AxisIndex ι) : l j ∈ orderedLow F 1 := by
    dsimp only [l]
    rw [← Complex.coe_smul]
    exact Submodule.add_mem _ (heLow j) (Submodule.smul_mem _ _
      (orderedLow_mono F (Nat.zero_le 1) (orderedLow_vac F)))
  have hAxis (j : AxisIndex ι) : Amplitude (axis T j) := by
    rcases j with ⟨i, _ | _⟩
    · exact (T.skew.1 i).1
    · exact (T.skew.1 i).2
  let e' (j : AxisIndex ι) := F.displacement f (l j)
  have hE (j : AxisIndex ι) : Graph (w.freeΦ (g j)).operator v (e' j) :=
    hShift (hg j) (he j)
  have hY (j : AxisIndex ι) : Graph (w.Φ (axis T j)).operator (U v) (U (e' j)) :=
    stationForceShift F hF V (hg j) (hAxis j) hf (hV j) (he j)
  have hZ (j : AxisIndex ι) : ∃ t, Graph (w.Φ (axis T j)).operator (U (e' j)) t := by
    obtain ⟨s, hs, _, _⟩ := low₁ F (hg j) (hStone (hg j)) (l j) (hl j)
    exact ⟨_, stationForceShift F hF V (hg j) (hAxis j) hf (hV j) hs⟩
  choose q hq using hZ
  let coeff (j : AxisIndex ι) := u j.1 j.2
  have hScaled (j : AxisIndex ι) : Amplitude (coeff j • g j) :=
    amplitude_smul (coeff j : ℂ) (hg j)
  obtain ⟨hbValid, hbSum⟩ := momentSumGraph F hDisp w (fun j => coeff j • g j)
    hScaled v (fun j => coeff j • e' j)
    (fun j => ordinary_graph_real_smul F (coeff j) (hStone (hg j)) (hStone (hScaled j))
      (hE j)) Finset.univ
  obtain ⟨y, hy, hyGraph, hyBound⟩ := hVac (show Amplitude b from hbValid)
  have hValue := graphUnique hyGraph hbSum
  have hWeak := (stationForceCount T u (U v) (fun j => U (e' j)) q hY hq 0).1
  have hyWeak (n : ι → ℕ) (a : T.rem.E) :
      ⟪T.V n a,V (F.displacement f y)⟫_ℂ = ⟪ladder T u n a,V v⟫_ℂ := by
    change ⟪T.V n a,U (F.displacement f y)⟫_ℂ = ⟪ladder T u n a,U v⟫_ℂ
    rw [hValue, map_sum]
    simpa only [ContinuousLinearMap.map_smul_of_tower] using hWeak n a
  have hDiff := amplitude_sub hr (show Amplitude b from hbValid)
  obtain ⟨eDiff, _, heDiff, heBound⟩ := hVac hDiff
  have hR := ordinary_graph_add F (show Amplitude b from hbValid) hDiff
    (hStone hbValid) (hStone hDiff) (hStone (amplitude_add hbValid hDiff)) hyGraph heDiff
  rw [show b + (r-b) = r by abel] at hR
  have hzEq := graphUnique hz hR
  have hError : z - F.displacement f y = F.displacement f eDiff := by
    rw [hzEq, add_sub_cancel_left]
  have hFactor : 0 ≤ 1 + normAmp f := by
    have h : 0 ≤ normAmp f := Real.sqrt_nonneg _
    linarith
  refine ⟨y, hy, ?_, ?_, hyWeak⟩
  · calc
      ‖y‖ ≤ D*(1+normAmp f)*normAmp b := hyBound
      _ ≤ C*(1+normAmp f) := by
        calc
          _ ≤ D*(1+normAmp f)*A := mul_le_mul_of_nonneg_left hb (mul_nonneg hD hFactor)
          _ ≤ D*(1+normAmp f)*(1+A) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD hFactor)
          _ = _ := by dsimp only [C]; ring
  · rw [hError, LinearIsometryEquiv.norm_map]
    refine heBound.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hFactor)
      (Real.sqrt_nonneg _)

end QG.Scalar.Measurements.Stations
