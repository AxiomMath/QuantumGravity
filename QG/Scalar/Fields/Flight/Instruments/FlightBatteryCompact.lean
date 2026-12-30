import QG.Scalar.Fields.Flight.Instruments.FlightBatteryLimit
import QG.Scalar.Fields.Flight.Instruments.FlightExchangeReturn
import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators
import QG.Scalar.Fields.Flight.Instruments.FlightProgramOn
import QG.Scalar.Fields.Flight.Instruments.FlightShiftCompact
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit
import QG.Scalar.Measurements.Stations.Writing.StationCopyMotion

/-! The actual program matrices stay strongly precompact on one installed
apparatus, even as the frame, phases and retuning slots vary. -/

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

open Scattering (tendsto_apply_of_uniform_bound)
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

variable (w : Field x) (D₀ : StationBatteryData Group Slot) (key : Group → Key)
    (I : Finset ι) (i : Group) (cap : ℕ)

local notation "Lab" => stationBatteryApparatus (ι := ι) x D₀ key zero_lt_one

/-- The table used to name the carrier plays no role in the family.
Each program has its own physical table, start, scale and stop. -/
def flightBatteryOperators (K : Set Amp) : Set (Op (Lab).H) :=
  {B | ∃ (D : StationBatteryData Group Slot) (l : ℝ) (hl : 0 < l)
    (T : OscFrame w ι) (X : StationBatteryExchange x D key hl T I i cap)
    (g : AxisIndex ↥I → Amp)
    (R : Return (stationBatteryApparatus (ι := ι) x D key hl) T I (fun _ => g))
    (out : Slot) (a s : ℝ),
    Shift (fun j => g (j,false)) (fun j => g (j,true)) ∧ (∀ j, g j ∈ K) ∧
    B = pullOp (stationCopyBattery (stationBatteryApparatus (ι := ι) x D key hl) l a s)
      (pullOp R.identify (X.program out))}

theorem flight_battery_compact (hk : Function.Injective key)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {K : Set Amp} (hK : IsCompact (ampLp '' K)) (hv : ∀ f ∈ K, Amplitude f) :
    FlightCompactOperators (flightBatteryOperators w D₀ key I i cap K) := by
  constructor
  · refine ⟨1,zero_le_one,?_⟩
    rintro B ⟨D,l,hl,T,X,g,R,out,u,s,_,_,rfl⟩
    exact (stationPullNorm _ _).trans
      ((stationPullNorm _ _).trans ((stationPullNorm _ _).trans X.cutBound))
  intro f hf
  choose D l hl T X g R out u s hShift hg hEq using hf
  obtain ⟨g₀,hg₀,σ,hσ,hLim⟩ := flight_shift_compact g hShift hK hv hg
  let tag (n : ℕ) := ((D (σ n)).nominal i,out (σ n))
  have hFreq : ∃ᶠ n in atTop, ∃ p, tag n = p := Frequently.of_forall fun n => ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := frequently_exists.mp hFreq
  obtain ⟨τ,hτ,hSlot⟩ := extraction_of_frequently_atTop hp
  let ρ := σ ∘ τ
  let lab := stationBatteryApparatus (ι := ι) x (D (ρ 0)) key (hl (ρ 0))
  let X₀ := X (ρ 0)
  let T₀ := T (ρ 0)
  obtain ⟨R₀⟩ := flight_partial_return a F basis hx lab T₀ I g₀ hg₀
  let A := X₀.program p.2
  have hFixed (n : ℕ) :
      ∃ R' : Return lab T₀ I (fun _ => g (ρ n)),
        pullOp (R (ρ n)).identify ((X (ρ n)).program (out (ρ n))) = pullOp R'.identify A := by
    have hn : (D (ρ n)).nominal i = (D (ρ 0)).nominal i :=
      congrArg Prod.fst ((hSlot n).trans (hSlot 0).symm)
    rw [show out (ρ n) = p.2 from congrArg Prod.snd (hSlot n)]
    exact flight_exchange_return a F basis hx (X (ρ n)) X₀ hn p.2 (R (ρ n))
  choose R' hA using hFixed
  let B := fun n => pullOp (R' n).identify A
  let B₀ := pullOp R₀.identify A
  have hLim' (j : AxisIndex ↥I) :
      Tendsto (fun n => normAmp (g (ρ n) j - g₀ j)) atTop (𝓝 0) :=
    (hLim j).comp hτ.tendsto_atTop
  have hStrong (v : lab.H.E) : Tendsto (fun n => B n v) atTop (𝓝 (B₀ v)) :=
    stationReturnLimit R₀ R' (flight_program_on hk X₀ p.2 R₀) hg₀
      (Eventually.of_forall (fun n => hShift (ρ n))) hLim' v
  have hBound (n : ℕ) : ‖B n‖ ≤ 1 :=
    (stationPullNorm _ _).trans ((stationPullNorm _ _).trans X₀.cutBound)
  let W := fun n => stationCopyBattery
    (stationBatteryApparatus (ι := ι) x (D n) key (hl n)) (l n) (u n) (s n)
  obtain ⟨V,δ,hδ,hW⟩ := flight_battery_limit (ι := ι) x key (D ∘ ρ)
    (l := l ∘ ρ) (fun n => hl (ρ n)) (u ∘ ρ) (s ∘ ρ)
  have hWait (v : lab.H.E) : Tendsto (fun n => W (ρ (δ n)) v) atTop (𝓝 (V v)) := hW v
  refine ⟨pullOp V B₀,ρ ∘ δ,(hσ.comp hτ).comp hδ,fun v => ?_⟩
  have hInner := tendsto_apply_of_uniform_bound (fun n => hBound (δ n))
    (hWait v) ((hStrong (V v)).comp hδ.tendsto_atTop)
  have hBoth := unitary_tendsto_apply (tendsto_unitary_symm_apply hWait) hInner
  refine hBoth.congr fun n => ?_
  rw [Function.comp_apply,hEq,hA]
  rfl

end QG.Scalar.Fields
