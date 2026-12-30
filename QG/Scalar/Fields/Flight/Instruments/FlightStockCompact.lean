import QG.Scalar.Fields.Flight.Instruments.FlightBatteryCompact
import QG.Scalar.Fields.Flight.Instruments.FlightLiftEq
import QG.Scalar.Fields.Flight.Instruments.FlightStockProgram
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow

/-! Strong precompactness on the common field and equipment legs of
the trial. No choice of a common idle complement is required. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Witness Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    {c : Constants} {x : Realized c}

variable (w : Field x) (key : Group → Key) (I : Finset ι) (i : Group) (cap : ℕ)
    {K Y : Hilbert} (Q : Split x.H K Y)
    (equip : Op (StationEquipment ι Key Group Slot) → Op Y)

def flightStockOperators (D : Set Amp) : Set (Op Y) :=
  {B | ∃ (E : StationBatteryData Group Slot) (l : ℝ) (hl : 0 < l)
    (T : OscFrame w ι) (X : StationBatteryExchange x E key hl T I i cap)
    (g : AxisIndex ↥I → Amp)
    (R : Return (stationBatteryApparatus (ι := ι) x E key hl) T I (fun _ => g))
    (out : Slot) (a s : ℝ) (H : Hilbert)
    (J : Split (stationBatteryApparatus (ι := ι) x E key hl).H H Y),
    (∀ A, Q.left.pull A = J.left.pull
      ((stationBatteryApparatus (ι := ι) x E key hl).split.left.pull A)) ∧
    (∀ A, equip A = J.left.pull
      ((stationBatteryApparatus (ι := ι) x E key hl).split.right.pull A)) ∧
    Shift (fun j => g (j,false)) (fun j => g (j,true)) ∧ (∀ j, g j ∈ D) ∧
    B = stationWaitedCut J R (X.program out) l a s}

theorem flight_stock_compact (hk : Function.Injective key)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f) :
    FlightCompactOperators (flightStockOperators w key I i cap Q equip D) := by
  constructor
  · refine ⟨1,zero_le_one,?_⟩
    rintro _ ⟨E,l,hl,T,X,g,R,out,u,s,H,J,_,_,_,_,rfl⟩
    exact (pullNorm J.left.toOperation _).trans ((stationPullNorm _ _).trans
      ((stationPullNorm _ _).trans ((stationPullNorm _ _).trans X.cutBound)))
  intro f hf
  choose E l hl T X g R out u s H J hQ hEquip hShift hg hEq using hf
  have hLab := flight_battery_compact w (E 0) key I i cap hk a F basis hx hD hd
  refine (hLab.idle (J 0)).2 f fun n => ?_
  let lab := stationBatteryApparatus (ι := ι) x (E n) key (hl n)
  let A := pullOp (stationCopyBattery lab (l n) (u n) (s n))
    (pullOp (R n).identify ((X n).program (out n)))
  refine ⟨A,⟨E n,l n,hl n,T n,X n,g n,R n,out n,u n,s n,hShift n,hg n,rfl⟩,?_⟩
  rw [hEq]
  exact flight_lift_eq lab.split (J 0) (J n)
    (fun B => (hQ 0 B).symm.trans (hQ n B))
    (fun B => (hEquip 0 B).symm.trans (hEquip n B)) A

theorem flight_stock_mem {l : ℝ} (hl : 0 < l) {H : Hilbert}
    (T : OscFrame w ι) (lab : Apparatus x) (J : Split lab.H H Y) (O : Op lab.H)
    (hQ : ∀ A, Q.left.pull A = J.left.pull (lab.split.left.pull A))
    (h : FlightStockProgram key T I i cap equip hl lab J O)
    {g : AxisIndex ↥I → Amp} (R : Return lab T I (fun _ => g))
    (hShift : Shift (fun j => g (j,false)) (fun j => g (j,true)))
    {D : Set Amp} (hg : ∀ j, g j ∈ D) (a s : ℝ) :
    stationWaitedCut J R O l a s ∈ flightStockOperators w key I i cap Q equip D := by
  cases h with
  | install E X out J hEquip =>
    exact ⟨E,l,hl,T,X,g,R,out,a,s,H,J,hQ,hEquip,hShift,hg,rfl⟩

end QG.Scalar.Fields
