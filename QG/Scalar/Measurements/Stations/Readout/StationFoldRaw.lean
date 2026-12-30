import QG.Scalar.Measurements.Stations.Readout.StationIdleFold
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryChannel
import QG.Scalar.Measurements.Stations.Readout.StationRawRecord

/-! Transfer the fixed-record raw comparison to the band-fold channels. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (ErrorLE_symm swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx

/-- Each band fold adds one complete-error term to the restricted raw comparison. -/
theorem foldRaw (b₀ : ℕ → B.idle.E) (hb : Orthonormal ℂ b₀)
    (r : ↥T.records) (y : B.idle.E) (hy : ‖y‖ = 1) (s t : ℝ)
    (joint : Mask → Unitary Y Y) (band : Mask → Fin k.s → Op Y)
    (Φ : Mask → Channel k.Message (Installed).output)
    (hJ : ∀ M X, Commute (unitaryOp (joint M)) (B.R.right.pull (B.U.right.pull X)))
    (hB : ∀ M j X, Commute (band M j) (B.R.right.pull (B.U.right.pull X)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    let fold := fun M (F : Op B.rest) => (Finset.univ : Finset (Fin k.s)).toList.foldl
      (fun E j => stationVacuum x B.R (sandwich (band M j) (B.R.right.pull E))) F
    let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
    (∀ M X, ‖X‖ ≤ 1 →
      ‖stationVacuum x B.R (sandwich (unitaryOp (joint M)) (B.R.right.pull X)) - fold M X‖ ≤ ε) →
    (∀ M X a b, ⟪a,(Φ M).pull X b⟫_ℂ = ⟪B.encoded a y,fold M (B.U.left.pull
      (B.X.right.pull (pullOp u ((Installed).blockRead X r)))) (B.encoded b y)⟫_ℂ) →
    ∀ (M : Mask) (V U : Unitary Y Y) (δ : ℝ), 0 ≤ δ →
      B.RawAligned sh sectors basis hx M r V U →
      (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs, ‖joint M v - a • V v‖ ≤ δ) →
      (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs, ‖joint five v - a • U v‖ ≤ δ) →
      restrictedError (Φ M).pull (Φ five).pull (memoryAlgebra Installed M) (ε+4*δ+ε) := by
  intro fold u hOp hRead
  obtain ⟨raw, hRaw, hCompare⟩ := B.rawRecord sh sectors basis hx r y hy s t
  obtain ⟨encode, read, hEncode, hStockRead⟩ := B.stockMaps sh sectors basis hx s t
  have hLift (X : Op (Installed).output) :
      B.U.left.pull ((read r).pull X) =
        B.U.left.pull (B.X.right.pull (pullOp u ((Installed).blockRead X r))) :=
    congrArg (fun O : Op B.stock => B.U.left.pull O) (hStockRead r X)
  have hFold (M : Mask) : ErrorLE (raw (joint M)).pull (Φ M).pull ε := by
    refine stationIdleFold (ι := Unit) B.R B.U b₀ hb y hy encode
      (fun _ => read r) (fun _ => unitaryOp (joint M)) (fun _ => band M) (fun _ => 1)
      (fun _ => hJ M) (fun _ => hB M) hε ⟨raw (joint M), fun _ => rfl⟩ ⟨Φ M, fun _ => rfl⟩
      ?_ ?_ ?_
    · intro E hE
      simpa only [Fintype.sum_unique, one_smul] using hOp M (E ()) (hE ())
    · intro X a b
      rw [Fintype.sum_unique]
      dsimp only
      rw [hEncode a y, hEncode b y, hLift X, hRaw (joint M) X a b]
      unfold stationVacuum
      rw [sandwichEntry (pairWith (swapLegs B.R) x.o), sandwichEntry (unitaryOp (joint M))]
      rfl
    · intro X a b
      rw [Fintype.sum_unique]
      dsimp only
      rw [one_smul, hEncode a y, hEncode b y, hLift X]
      exact hRead M X a b
  intro M V U δ hδ hAligned hM hFive
  exact station_restrictedError_triangle
    (station_restrictedError_triangle (station_restrictedError_of_errorLE (ErrorLE_symm (hFold M)))
      (hCompare M V U (joint M) (joint five) δ hδ hAligned hM hFive))
    (station_restrictedError_of_errorLE (hFold five))

end StationSharpRows

end QG.Scalar.Measurements.Stations
