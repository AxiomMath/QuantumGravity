import QG.Scalar.Measurements.Stations.Pulses.StationPulseImplement
import QG.Scalar.Measurements.Stations.Pulses.StationMomentVacuum
import QG.Scalar.Measurements.Stations.Writing.StationMoveTransport
import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates

/-! Transport of the actual returned operator using the central quadratic,
including spatial multiplicity and all equipment observables. -/

noncomputable section
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}
    {g : ℝ → AxisIndex ↥I → Amp}

/-- Choose the ordinary number columns once. For every represented date
the quadratic with constant term exactly C.coefficient implements the
matrix transport for arbitrary choices of both return identifications. -/
theorem stationPulsePhysical (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (C : Central (w := w) lab g)
    (hI : ∀ i, C.ambient (i,true) = Complex.I • C.ambient (i,false))
    (hg : Shift (fun i => g 0 (i,false)) (fun i => g 0 (i,true)))
    (E : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ) :
    let A := C.position
    let D := C.velocity
    let Q := stationPulseCoefficient (stationPulseJet A E + stationPulseBend A D)
    let d := Fintype.card (AxisIndex ↥I)
    symplecticAdjoint A * D + symplecticAdjoint D * A = 0 →
    symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0 →
    ∃ (J : Columns x.H (Fin C.modes → ℕ))
      (R : AxisIndex (Fin C.modes) → Module.End ℂ x.H.E),
      let V := stationMomentCore (fun n => J.V n)
      (∃ z : J.rem.E, J.V 0 z = x.F.o ∧ ‖z‖ = 1) ∧
      StationMomentLadder (fun n => J.V n) R ∧
      (∀ i v, v ∈ V → R i v ∈ V ∧
        Graph (w.freeΦ (Real.sqrt 2 • C.ambient i)).operator v (R i v)) ∧
      ∀ (s : ℝ) (B : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ),
      Shift (fun i => g s (i,false)) (fun i => g s (i,true)) →
      (∀ j, g s j =ᵐ[volume] ∑ i, B i j • C.ambient i) →
      ∀ M ω : ℝ, 1 ≤ M → 0 ≤ ω → ‖A‖ ≤ M → ‖B‖ ≤ M →
      ‖D‖ ≤ M*ω → ‖E‖ ≤ M*ω^2 →
      let ρ := ω * |s|
      M*ρ ≤ 1 → 8*M^3*(M*ρ) ≤ 1/2 →
      ‖B-A‖ ≤ M*ρ → ‖B-A-s • D‖ ≤ M*ρ^2 →
      ‖B-A-(s • D + s^2 • E)‖ ≤ M*ρ^3 →
      C.coefficientᵀ = C.coefficient ∧ Qᵀ = Q ∧
      C.coefficient.rank ≤ 3*d ∧ Q.rank ≤ 6*d ∧
      ‖C.coefficient‖ ≤ (1/4)*((2*M+M^3)*M*ω) ∧
      ‖Q‖ ≤ (1/4)*(((2*M+M^3)*M + 2*M^4)*ω^2) ∧
      ∃ Y : Matrix (AxisIndex (Fin C.modes)) (AxisIndex (Fin C.modes)) ℝ,
        Yᵀ = Y ∧ Y.rank ≤ 12*d ∧ ‖Y‖ ≤ (1/4)*(stationPulseTransportCost M*ω^3) ∧
        let X := C.coefficient + s • Q + s^2 • Y
        Xᵀ = X ∧ X.rank ≤ 3*d ∧
        ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H), Stone G U ∧
          IsGraphCore G.operator (V : Set x.H.E) ∧
          (∀ v ∈ V, Graph G.operator v (stationMomentRaw R X v)) ∧
          ∀ (Z : Return lab T I g) (W : Return lab T I (fun _ => g s)) (O : Op lab.H),
            StationMatrixOn lab.split (g 0) (pullOp Z.identify O) →
            pullOp W.identify O =
              pullOp (stationPrefixIdleLift lab.split (U (-s))).symm (pullOp Z.identify O) := by
  intro A D Q d hd he
  have hS : x.F = S.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have hf := stationAxis_valid C.symplectic
  obtain ⟨J,hJ⟩ := stationMomentOrdinary a S b hx w C.ambient C.symplectic
  obtain ⟨z,hz,hunit⟩ := stationMomentVacuum w S hS C.ambient hf hI J hJ
  obtain ⟨R,hR,hgR⟩ := stationMomentCore_actions (fun n => J.V n)
    (fun i => w.freeΦ (Real.sqrt 2 • C.ambient i)) hJ
  refine ⟨J,R,⟨z,?_,hunit⟩,hR,fun i v hv => ⟨(hgR i v hv).1,(hgR i v hv).2.1⟩,?_⟩
  · rw [hS]
    exact hz
  intro s B hgs hB M ω hM hω ha hb hD hE ρ hρ hsmall hΔ h₁ h₂
  have hA' := (stationSkew_coordinates C.symplectic hg A C.central).2
  have hB' := (stationSkew_coordinates C.symplectic hgs B hB).2
  obtain ⟨hp,hq,rp,rq,bp,bq,Y,hy,ry,by',hX,rX,G,U,hU,hV,hact,hline⟩ :=
    stationPulseImplement S (by rw [hS]; rfl) w C.ambient hf J R hR
      (fun i v hv => (hgR i v hv).2.1) A B D E hA' hB' hd he hM hω ha hb hD hE s
      hρ hsmall hΔ h₁ h₂
  refine ⟨hp,hq,rp,rq,bp,bq,Y,hy,ry,by',hX,rX,G,U,hU,hV,hact,?_⟩
  intro Z W O hO
  exact stationMoveTransport Z W hO (U (-s))
    (fun j => (hline j (stationAxis_valid hg j) (stationAxis_valid hgs j) (C.central j) (hB j)).2)

end QG.Scalar.Measurements.Stations
