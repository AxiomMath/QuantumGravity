import QG.Scalar.Measurements.Stations.Writing.StationWriter
import QG.Scalar.Laboratory.NewtonDirectBill
import QG.Canonical.BlackHoles.ExchangeAdmission

/-! The true energy of the entrance vacuum on the assigned field. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Scalar.Laboratory
open QG.ScalarModel.Null (entrance)

open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private newton_mean_of_rms from QG.Scalar.Laboratory.NewtonOpeningBills
open private lintegral_eq_ofReal_rawMean from QG.Scalar.Laboratory.NewtonDirectBill
open private pureMean from QG.Canonical.BlackHoles.ExchangeAdmission

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- At a fixed positive scale the entrance sends the assigned vacuum to the
Newton launch. Its RMS bill gives both bounds on the same physical density. -/
theorem stationEntrance_lower_of_rms
    {f : Factors x} (hf : Assigned x f) (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    (z : Label) {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hmE : m ≤ x.Q.cutoff.chart.energy z)
    (hrms : rms x.D.energy (launch w z L)
      (L * x.Q.cutoff.chart.energy z) (L * (m / 2))) :
    let blank := stationEntranceBlank w z L
    L * m / 2 ≤ stateMean blank x.D.energy ∧
      MeanBound blank x.D.energy (L * (x.Q.cutoff.chart.energy z + m / 2)) := by
  have hScale : x.F.scaling L = S.scaling L := by rw [hS]; rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hf
  have hLaunch : entrance w z L x.o = launch w z L := by
    change w.W (L • dilate L (amplitude c.hbar z)) (x.J (x.F.scaling L x.o)) =
      w.W (L • dilate L (amplitude c.hbar z)) x.o
    rw [hScale, ho, S.scaling_vac hL, hJ, ho]
  obtain ⟨hDomain, hError⟩ := newton_mean_of_rms (w := w) hrms
  have hChart := mul_le_mul_of_nonneg_left hmE hL.le
  have hlower : L * m / 2 ≤ rawMean x.D.energy (launch w z L) := by
    linarith only [hChart, (abs_lt.mp hError).1, mul_div_assoc L m 2]
  have hupper : rawMean x.D.energy (launch w z L) ≤
      L * (x.Q.cutoff.chart.energy z + m / 2) := by
    rw [mul_add]
    linarith only [(abs_lt.mp hError).2]
  let blank := stationEntranceBlank w z L
  have hMean : blank.mean x.D.energy = ENNReal.ofReal (rawMean x.D.energy (launch w z L)) := by
    dsimp only [blank,stationEntranceBlank]
    rw [pureMean, hLaunch, lintegral_eq_ofReal_rawMean x.D.positive hDomain]
  have hPos := (by positivity : 0 ≤ L * m / 2).trans hlower
  refine ⟨?_, hMean.le.trans (ENNReal.ofReal_le_ofReal hupper), hPos.trans hupper⟩
  change L * m / 2 ≤ (blank.mean x.D.energy).toReal
  rw [hMean, ENNReal.toReal_ofReal hPos]
  exact hlower

end QG.Scalar.Measurements.Stations
