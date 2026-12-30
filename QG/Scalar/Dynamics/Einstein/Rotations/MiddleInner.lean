import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArc
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRanges

/-! Compose the two middle transfers at their common endpoint. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows)
open RadialRegistration (base)
open QG.Geometry (freeEnergy)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- A single middle colour follows a classical arc and transfers between
the corresponding canonical energy representatives. -/
def MiddleStep (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (W : Windows) (U : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {L b : ℕ → ℝ} {x : ℕ → Amp}, Tendsto L atTop atTop → Tendsto b atTop (𝓝 0) →
    (∀ n, 0 < b n) → (∀ n, b n ≤ openingRadius W 1 (L n)) → MiddleInput b x →
    ∃ I f, MiddleArc C w I L b x f ∧
      BroadTransfer (base c) completedSectors L
        (fun n => L n • toAmp c (toEnergy c (x n)))
        (fun n => L n • toAmp c (toEnergy c (f n 1))) (fun _ => U)

/-- The two middle colours give the inner opening comparison at the exact
shear center. The two arc drifts control the final energy label. -/
theorem middle_inner {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {W : Windows}
    {U V : Unitary completedHilbert completedHilbert}
    (hU : MiddleStep C w W U) (hV : MiddleStep C w W V) : OpeningInner c (U.trans V) W := by
  intro m z L b u hL hp hb hu
  let x (n : ℕ) := responseLargeKickCenterLabel (lateShear c) (hp n) (amplitude c.hbar (b n • u n))
  have hbPos (n : ℕ) : 0 < b n := (hu n).2.2.1
  have hCap (n : ℕ) : b n ≤ openingRadius W 1 (L n) := (hu n).2.2.2
  have hx : MiddleInput b x := middle_shear (lateShear c) z hp hb
    (fun n => ⟨(hu n).1, (hu n).2.1, hbPos n⟩)
  have hOne : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨I, f, hf, hTU⟩ := hU hL hb hbPos hCap hx
  obtain ⟨J, g, hg, hTV⟩ := hV hL hb hbPos hCap (hf.exit hOne)
  refine ⟨fun n => toEnergy c (g n 1), (hg.exit hOne).rotation ?_, ?_⟩
  · intro j δ hδ
    filter_upwards [hf.drift j (δ / 2) (half_pos hδ), hg.drift j (δ / 2) (half_pos hδ)]
      with n hFirst hSecond
    change normAmp (weightAmp (labelWeight j) (g n 1 - x n)) ≤ δ * b n
    have hSplit : weightAmp (labelWeight j) (g n 1 - x n) =
        weightAmp (labelWeight j) (g n 1 - f n 1) +
          weightAmp (labelWeight j) (f n 1 - x n) := by
      simp only [weightAmp_sub, sub_add_sub_cancel]
    have hFirstAmp : Amplitude (weightAmp (labelWeight j) (f n 1 - x n)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hf.weighted n 1 j) (hx.weighted n j)
    have hSecondAmp : Amplitude (weightAmp (labelWeight j) (g n 1 - f n 1)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hg.weighted n 1 j) (hf.weighted n 1 j)
    rw [hSplit]
    exact (normAmp_add_bound hSecondAmp hFirstAmp).trans
      ((add_le_add (hSecond 1 hOne) (hFirst 1 hOne)).trans_eq (by ring))
  · obtain ⟨Q, hQ⟩ := BroadTransfer.trans hL hTU hTV
    refine ⟨Q, hQ.congr ?_ (Eventually.of_forall fun _ _ => rfl)⟩
    refine Eventually.of_forall fun n v => ?_
    have hRound := toAmp_toEnergy c (x n)
    have hAmp := (amplitude_congr hRound).mpr (hx.valid n)
    have hDisp := completedSectors.displacement_congr
      (line_valid hAmp (L n)) (line_valid (hx.valid n) (L n)) (hRound.const_smul (L n))
    have hFrame : pulseLabFrame (base c) completedSectors (L n)
        (L n • toAmp c (toEnergy c (x n))) =
        pulseLabFrame (base c) completedSectors (L n) (L n • x n) := by
      exact congrArg (fun D : Unitary completedHilbert completedHilbert =>
        D.trans ((base c).F.scaling (L n))) hDisp
    rw [hFrame]
    rfl

end QG.Scalar.Dynamics.Einstein
