import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadGate
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection

/-! Energy windows that agree on the outer colour band give the same
compressed action on vectors admitted by the tapered gate. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newton_colour_mono)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- The incident band lies in the plateau of the tapered energy gate. -/
theorem broad_gate_band (c : Constants) {d : ℝ} (hd : 0 < d) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := broadGate c d (13/4) (15/4)
    ∀ v, E.P (newtonColourBand d 3) v = v → G v = v := by
  intro E G v hv
  obtain ⟨_, _, _, _, _, hPlateau⟩ := broad_gate c (α := 13/4) (β := 15/4) hd
    (by norm_num) (by norm_num) (by norm_num)
  have hInner := outer_projection_of_subset E (I := newtonColourBand d 3)
    (J := newtonColourBand d (13/4)) measurableSet_Icc measurableSet_Icc
    (newton_colour_mono hd (by norm_num)) v
  rw [hv] at hInner
  have hFix : G (E.P (newtonColourBand d (13/4)) v) = E.P (newtonColourBand d (13/4)) v :=
    DFunLike.congr_fun hPlateau v
  simpa only [hInner] using hFix

/-- Agreement of the two windows on band four gives equality on gated
inputs. On band three, the compressed output also lies in the plateau. -/
theorem broad_gate_agreement (c : Constants) {d : ℝ} (hd : 0 < d) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : newtonColourBand d 4 ∩ A = newtonColourBand d 4 ∩ B) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := broadGate c d (13/4) (15/4)
    ∀ (T : completedHilbert.E → completedHilbert.E) (n : ℕ),
      (∀ p ∈ Icc (0 : ℝ) 10, ∀ v, finiteCount (base c) n v →
        E.P (newtonColourBand d p) v = v →
        E.P (newtonColourBand d (p + 3/16)) (T v) = T v) →
      ∀ v, finiteCount (base c) n v →
        let X := fun u => E.P A (T (E.P A u))
        let Y := fun u => E.P B (T (E.P B u))
        Y (G v) = X (G v) ∧ (E.P (newtonColourBand d 3) v = v → G (X v) = Y (G v)) := by
  intro E G T n hTransfer v hv X Y
  obtain ⟨_, _, _, hGateCount, hSupport, hPlateau⟩ :=
    broad_gate c (α := 13/4) (β := 15/4) hd (by norm_num) (by norm_num) (by norm_num)
  have hWiden {p q : ℝ} {u : completedHilbert.E} (hpq : p ≤ q)
      (hu : E.P (newtonColourBand d p) u = u) : E.P (newtonColourBand d q) u = u := by
    have hSub := outer_projection_of_subset E (I := newtonColourBand d p)
      (J := newtonColourBand d q) measurableSet_Icc measurableSet_Icc
      (newton_colour_mono hd hpq) u
    simpa only [hu] using hSub
  have hPreserve {S : Set ℝ} (hS : MeasurableSet S) {p : ℝ} {u : completedHilbert.E}
      (hu : E.P (newtonColourBand d p) u = u) :
      E.P (newtonColourBand d p) (E.P S u) = E.P S u := by
    have hBand : MeasurableSet (newtonColourBand d p) := measurableSet_Icc
    have hComm : E.P (newtonColourBand d p) * E.P S = E.P S * E.P (newtonColourBand d p) := by
      rw [← E.inter _ _ hBand hS, ← E.inter _ _ hS hBand, inter_comm]
    exact (DFunLike.congr_fun hComm u).trans (congrArg (E.P S) hu)
  let I := newtonColourBand d 4
  have hI : MeasurableSet I := measurableSet_Icc
  have hCut : E.P B * E.P I = E.P A * E.P I := by
    rw [← E.inter _ _ hB hI, ← E.inter _ _ hA hI, inter_comm B I, inter_comm A I, h]
  have hSame {u : completedHilbert.E} (hu : E.P I u = u) : E.P B u = E.P A u := by
    have hApply : E.P B (E.P I u) = E.P A (E.P I u) := DFunLike.congr_fun hCut u
    simpa only [hu] using hApply
  have hGateBand : E.P (newtonColourBand d (15/4)) (G v) = G v :=
    DFunLike.congr_fun hSupport v
  have hGateCountA : finiteCount (base c) n (E.P A (G v)) :=
    outer_energy_project_finiteCount hA (hGateCount n v hv)
  have hAgreement : Y (G v) = X (G v) := by
    have hIn := hSame (hWiden (by norm_num : (15/4 : ℝ) ≤ 4) hGateBand)
    have hOut := hTransfer (15/4) (by norm_num [mem_Icc]) _ hGateCountA (hPreserve hA hGateBand)
    change E.P B (T (E.P B (G v))) = E.P A (T (E.P A (G v)))
    rw [hIn]
    exact hSame (hWiden (by norm_num : (15/4 + 3/16 : ℝ) ≤ 4) hOut)
  refine ⟨hAgreement, ?_⟩
  intro hIncident
  have hInner : E.P (newtonColourBand d (13/4)) (X v) = X v :=
    hWiden (by norm_num : (3 + 3/16 : ℝ) ≤ 13/4)
      (hPreserve hA (hTransfer 3 (by norm_num [mem_Icc]) _
        (outer_energy_project_finiteCount hA hv) (hPreserve hA hIncident)))
  have hFix : G (E.P (newtonColourBand d (13/4)) (X v)) = E.P (newtonColourBand d (13/4)) (X v) :=
    DFunLike.congr_fun hPlateau (X v)
  rw [hInner] at hFix
  rw [hFix, hAgreement, broad_gate_band c hd v hIncident]

end QG.Scalar.Dynamics.Radiation
