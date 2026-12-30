import QG.Canonical.StationFlags
import QG.Scalar.Fields.Operators.ShiftPlane

/-! A single finite canonical frame for a finite family of amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open private ampLp_finite_sum real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem stationCentralFrame_valid {α : Type} (g : α → Amp)
    (hg : ∀ j, Amplitude (g j)) {u : RealFrameAmbient}
    (hu : u ∈ Submodule.span ℂ (Set.range fun j => ampLp (g j))) :
    Amplitude (frameRep u) := by
  refine ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp u, ?_⟩
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    filter_upwards [(hg j).2, frameRep_ampLp (hg j)] with k hk he
    exact he ▸ hk
  | zero =>
    filter_upwards [realFrame_rep_zero] with k hk
    rw [hk]
    exact screen_zero k
  | add v w _ _ hv hw =>
    filter_upwards [hv, hw, frameRep_add v w] with k hvk hwk he
    rw [he]
    exact screen_add hvk hwk
  | smul z v _ hv =>
    filter_upwards [hv, frameRep_smul z v] with k hvk he
    rw [he]
    exact screen_smul z hvk

private def stationCentralAxes {n : ℕ} (q : Fin n → Amp) (i : AxisIndex (Fin n)) : Amp :=
  if i.2 then (Complex.I / 2) • q i.1 else q i.1

private theorem stationCentralAxes_shift {n : ℕ} (q : Fin n → Amp)
    (hq : ∀ i, Amplitude (q i)) (hGram : ∀ i j, pairAmp (q i) (q j) = if i = j then 1 else 0) :
    Shift (fun i => stationCentralAxes q (i,false)) (fun i => stationCentralAxes q (i,true)) := by
  refine ⟨fun i => ⟨hq i, amplitude_smul _ (hq i)⟩, fun i j => ?_⟩
  change (pairAmp (q i) (q j)).im = 0 ∧
    (pairAmp ((Complex.I / 2) • q i) ((Complex.I / 2) • q j)).im = 0 ∧
    2 * (pairAmp (q i) ((Complex.I / 2) • q j)).im = _
  rw [pair_smul_left, pair_smul_right, hGram]
  by_cases h : i = j
  · norm_num [h, Complex.div_im, Complex.div_re, Complex.mul_im]
  · simp [h]

private def stationCentralCoordinates {n : ℕ} (z : Fin n → ℂ) (i : AxisIndex (Fin n)) : ℝ :=
  if i.2 then 2 * (z i.1).im else (z i.1).re

private theorem stationCentralCoordinates_sum {n : ℕ} (q : Fin n → Amp) (z : Fin n → ℂ) :
    (∑ i : AxisIndex (Fin n), stationCentralCoordinates z i • stationCentralAxes q i) =
      ∑ i, z i • q i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  change (2 * (z i).im) • ((Complex.I / 2) • q i) + (z i).re • q i = z i • q i
  rw [real_smul_amp, real_smul_amp, smul_smul, ← add_smul]
  congr 1
  calc
    _ = (↑(z i).re : ℂ) + ↑(z i).im * Complex.I := by push_cast; ring
    _ = _ := Complex.re_add_im (z i)

/-- Any finite list of valid amplitudes has real coordinates on one
canonical frame, including lists with dependent or zero columns. -/
theorem stationCentralFrame_exists {α : Type} [Fintype α] (g : α → Amp)
    (hg : ∀ j, Amplitude (g j)) :
    ∃ (n : ℕ) (f : AxisIndex (Fin n) → Amp) (a : Matrix (AxisIndex (Fin n)) α ℝ),
      Shift (fun i => f (i,false)) (fun i => f (i,true)) ∧
      ∀ j, g j =ᵐ[volume] ∑ i, a i j • f i := by
  let S := Submodule.span ℂ (Set.range fun j => ampLp (g j))
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let n := Module.finrank ℂ S
  let b : OrthonormalBasis (Fin n) ℂ S := stdOrthonormalBasis ℂ S
  let q (i : Fin n) := frameRep (b i : RealFrameAmbient)
  have hq (i : Fin n) : Amplitude (q i) := stationCentralFrame_valid g hg (b i).property
  have hqLp (i : Fin n) : ampLp (q i) = (b i : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (hq i))
  have hGram (i j : Fin n) : pairAmp (q i) (q j) = if i = j then 1 else 0 := by
    rw [← ampLp_inner (hq i) (hq j), hqLp i, hqLp j]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  let u (j : α) : S := ⟨ampLp (g j), Submodule.subset_span ⟨j,rfl⟩⟩
  let z (j : α) (i : Fin n) : ℂ := ⟪b i, u j⟫_ℂ
  refine ⟨n, stationCentralAxes q, fun i j => stationCentralCoordinates (z j) i,
    stationCentralAxes_shift q hq hGram, fun j => ?_⟩
  simp only [stationCentralCoordinates_sum]
  have hBasis : (∑ i : Fin n, z j i • (b i : RealFrameAmbient)) = ampLp (g j) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg S.subtype (b.sum_repr' (u j))
  have hSum := ampLp_finite_sum Finset.univ (fun i => z j i • q i)
    (fun i => amplitude_smul (z j i) (hq i))
  have hLp : ampLp (∑ i, z j i • q i) = ampLp (g j) := by
    simpa only [ampLp_smul, hq, hqLp, hBasis] using hSum.2
  exact (frameRep_ampLp (hg j)).symm.trans (hLp ▸ frameRep_ampLp hSum.1)

end QG.Scalar.Measurements.Stations
