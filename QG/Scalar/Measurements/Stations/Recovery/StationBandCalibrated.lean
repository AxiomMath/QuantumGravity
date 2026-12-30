import QG.Scalar.Measurements.Stations.Recovery.StationBandInstalled
import QG.Scalar.Measurements.Stations.Recovery.StationBandProductIdentity
import QG.Scalar.Measurements.Stations.Readout.StationProgramLocal
import QG.Scalar.Measurements.Stations.Readout.StationReaderApart

/-! The ordinary marginal on the full number algebra of a calibrated reader band. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 400000

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness
open Canonical Canonical.Stations Canonical.StationFlags
open scoped Classical

open private stationBandInstalledPremises from QG.Scalar.Measurements.Stations.Recovery.StationBandInstalled

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {k : Scale N}
    {L C : ℝ} {S : History → Tangent} {C₅ : Encoder} {E : Code k C₅}
    {A : Slots P k} {θ : P.box} {T : PilotPlan w P N L C}
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis) (hx : x.θ.boundary = a.boundary F basis)
    (W : Writer w S P A E θ L C) (D : Reader w S A T) (β : P.box) (hL : 0 < L)
    (W' : ∀ θ, Writer w S P A E θ L C)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W' M r i ≤ e₀)
variable {K I V Y I₀ I₁ : Hilbert} (X : Split W.lab.equipment (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment K)
    (U : Split K I V) (R : Split x.H V Y) (J₀ : Split W.lab.H I₀ Y) (J₁ : Split (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.H I₁ Y)
    (h₀ : ∀ B, R.left.pull B = J₀.left.pull (W.lab.split.left.pull B))
    (h₁ : ∀ B, R.left.pull B = J₁.left.pull ((stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.split.left.pull B))
    (eW : ∀ B, J₀.left.pull (W.lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B)))
    (eD : ∀ B : Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment,
      J₁.left.pull ((stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B)))
    (hw : StationWriterApart W) (mask : Mask) (r : ScalarModel.Stations.Record)
    (V₀ V₁ : Fin k.s → ℝ → Unitary Y Y)
    (hV₀ : ∀ i, StationSolution (fun s => J₀.left.pull
      (stationWriterCommand a F basis hx W β hL i s)) 0 (V₀ i))
    (hV₁ : ∀ i, StationSolution (fun s => J₁.left.pull
      (∑ l, stationReaderCommand a F basis hx (stationCalibratedReader D W' a F basis hx hL e₀ he bound) β hL r mask (i,l) s)) T.finish (V₁ i))
private theorem stationCalibratedProgramLocal (i : Fin k.s) (B : Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment)
    (hLocal : ∀ C : Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment,
      (∀ j : A.layout.Ports, j.2.1 = i → ∀ n m, Commute C (stationNumberMove (stationBatteryColumns (ι := A.layout.Ports) x
        (readerBatteryData T.records e₀ he (stationReferenceReaderGap D W') bound)
        (stationReaderFlagKey A.layout) hL) j n m)) →
      Commute C B) :
    let installed := stationCalibratedReader D W' a F basis hx hL e₀ he bound
    ∀ (j : Fin k.s), j ≠ i → ∀ (l : Fin 5 × Fin A.layout.rows) (s : ℝ),
      Commute (pullOp (stationCopyBattery installed.lab L T.finish s) (installed.programV mask r (j,l)))
        (installed.lab.split.right.pull B) := by
  intro installed j hji l s
  let charge := readerBatteryData T.records e₀ he (stationReferenceReaderGap D W') bound
  let key := stationReaderFlagKey A.layout
  let lab := stationBatteryApparatus (ι := A.layout.Ports) x charge key hL
  let exchange := stationBatteryExchange x charge key hL (D.frame r (j,l)) (A.layout.group (j,l))
    (j,l) ⌊C*k.cols⌋₊
  let J := (Finset.univ : Finset A.layout.Ports).filter fun p => p.2.1 = i
  have hJ : Disjoint (A.layout.group (j,l)) J := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hBand
    have hGroup := ((A.layout.mem_group p (j,l)).mp hp).1
    have hBand := (Finset.mem_filter.mp hBand).2
    exact hji (hGroup.symm.trans hBand)
  change Commute
    (pullOp (stationCopyBattery lab L T.finish s) (exchange.program (stationReaderExit T.records mask r)))
    (lab.split.right.pull B)
  apply exchange.program_local (stationReaderExit T.records mask r) T.finish s J hJ B
  intro C hC
  apply hLocal C
  intro p hp n m
  exact hC p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩) n m

include h₀ h₁ eW eD hw hV₀ hV₁ in
theorem stationBandCalibrated (t u : ℝ) (i : Fin k.s) (B : Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment)
    (hLocal : ∀ C : Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment,
      (∀ j : A.layout.Ports, j.2.1 = i → ∀ n m, Commute C (stationNumberMove (stationBatteryColumns (ι := A.layout.Ports) x
        (readerBatteryData T.records e₀ he (stationReferenceReaderGap D W') bound)
        (stationReaderFlagKey A.layout) hL) j n m)) →
      Commute C B) :
    let test := U.left.pull (X.right.pull B)
    let word := fun j => unitaryOp (V₁ j u) * unitaryOp (V₀ j t)
    (Finset.univ : Finset (Fin k.s)).toList.foldl (fun E j => stationVacuum x R
      (sandwich (word j) (R.right.pull E))) test =
      stationVacuum x R (sandwich (word i) (R.right.pull test)) := by
  let installed := stationCalibratedReader D W' a F basis hx hL e₀ he bound
  have hReaderApart := stationCalibratedReader_apart D W' a F basis hx hL e₀ he bound
  exact stationBandInstalled a F basis hx W installed β hL X U R J₀ J₁ h₀ h₁ eW eD hw hReaderApart
    mask r V₀ V₁ hV₀ hV₁ t u i B (stationCalibratedProgramLocal a F basis hx D hL W' e₀ he bound mask r i B hLocal)

include h₀ h₁ eW eD hw hV₀ hV₁ in
theorem stationBandCalibratedProduct (t u : ℝ) (B : Fin k.s → Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment)
    (hLocal : ∀ i, ∀ C : Op (stationCalibratedReader D W' a F basis hx hL e₀ he bound).lab.equipment,
      (∀ j : A.layout.Ports, j.2.1 = i → ∀ n m, Commute C (stationNumberMove (stationBatteryColumns (ι := A.layout.Ports) x
        (readerBatteryData T.records e₀ he (stationReferenceReaderGap D W') bound)
        (stationReaderFlagKey A.layout) hL) j n m)) →
      Commute C (B i)) :
    let test := fun i => U.left.pull (X.right.pull (B i))
    let word := fun j => unitaryOp (V₁ j u) * unitaryOp (V₀ j t)
    let step := fun (E : Op V) (j : Fin k.s) => stationVacuum x R
      (sandwich (word j) (R.right.pull E))
    ∀ l : List (Fin k.s), l.Nodup →
      (Finset.univ : Finset (Fin k.s)).toList.foldl step (l.map test).prod =
        (l.map fun j => step (test j) j).prod := by
  let installed := stationCalibratedReader D W' a F basis hx hL e₀ he bound
  have hReaderApart := stationCalibratedReader_apart D W' a F basis hx hL e₀ he bound
  obtain ⟨hApart, hBandCommute⟩ :=
    stationBandInstalledPremises a F basis hx W installed β hL X U R J₀ J₁ h₀ h₁ eW eD hw hReaderApart
      mask r V₀ V₁ hV₀ hV₁ t u
  let bandUnitary := fun j => (V₀ j t).trans (V₁ j u)
  let test := fun j => U.left.pull (X.right.pull (B j))
  refine stationBandProductIdentity R bandUnitary test hApart ?_
  intro i j hij
  exact hBandCommute (B i) j
    (stationCalibratedProgramLocal a F basis hx D hL W' e₀ he bound mask r i (B i) (hLocal i) j hij.symm)

end QG.Scalar.Measurements.Stations
