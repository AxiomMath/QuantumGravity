import QG.Scalar.Measurements.Stations.Pulses.StationMomentMotion
import QG.Scalar.Measurements.Stations.Pulses.StationPulseTransport

/-! Implement the moving station frame with its specified central jet on
the ordinary Hilbert space, keeping the quadratic core for all times. -/

noncomputable section
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {α β : Type} [Fintype α] [Fintype β]

/-- A and B are the two returned lists, D the first derivative and E half
the second derivative. Each logarithm acts on the same chosen number
columns, including at s = 0. Rank bounds refer to the port axes. -/
theorem stationPulseImplement (S : Sectors x.H) (hs : x.F.D = S.displacement)
    (w : Field x) (f : AxisIndex α → Amp) (hf : ∀ i, Amplitude (f i))
    (T : Columns x.H (α → ℕ)) (R : AxisIndex α → Module.End ℂ x.H.E)
    (h : StationMomentLadder (fun n => T.V n) R)
    (hr : ∀ i v, v ∈ stationMomentCore (fun n => T.V n) →
      Graph (w.freeΦ (Real.sqrt 2 • f i)).operator v (R i v))
    (A B D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) (hB : symplecticAdjoint B * B = 1)
    (hd : symplecticAdjoint A * D + symplecticAdjoint D * A = 0)
    (he : symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0)
    {M ω : ℝ} (hM : 1 ≤ M) (hω : 0 ≤ ω) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M)
    (hD : ‖D‖ ≤ M*ω) (hE : ‖E‖ ≤ M*ω^2) (s : ℝ) :
    let ρ := ω * |s|
    M*ρ ≤ 1 → 8*M^3*(M*ρ) ≤ 1/2 →
    ‖B-A‖ ≤ M*ρ → ‖B-A-s • D‖ ≤ M*ρ^2 →
    ‖B-A-(s • D + s^2 • E)‖ ≤ M*ρ^3 →
    let d := Fintype.card (AxisIndex β)
    let P := stationPulseCoefficient (stationPulseJet A D)
    let Q := stationPulseCoefficient (stationPulseJet A E + stationPulseBend A D)
    let V := stationMomentCore (fun n => T.V n)
    Pᵀ = P ∧ Qᵀ = Q ∧ P.rank ≤ 3*d ∧ Q.rank ≤ 6*d ∧
    ‖P‖ ≤ (1/4)*((2*M+M^3)*M*ω) ∧
    ‖Q‖ ≤ (1/4)*(((2*M+M^3)*M + 2*M^4)*ω^2) ∧
    ∃ Y : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      Yᵀ = Y ∧ Y.rank ≤ 12*d ∧ ‖Y‖ ≤ (1/4)*(stationPulseTransportCost M*ω^3) ∧
      let X := P + s • Q + s^2 • Y
      Xᵀ = X ∧ X.rank ≤ 3*d ∧
      ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H), Stone G U ∧
        IsGraphCore G.operator (V : Set x.H.E) ∧
        (∀ v ∈ V, Graph G.operator v (stationMomentRaw R X v)) ∧
        ∀ j, ∀ {a b : Amp}, Amplitude a → Amplitude b →
          a =ᵐ[volume] ∑ i, A i j • f i → b =ᵐ[volume] ∑ i, B i j • f i →
          (∀ v z, Graph (w.freeΦ a).operator v z →
            Graph (w.freeΦ b).operator (U (-s) v) (U (-s) z)) ∧
          ∀ (t : ℝ) v, U (-s) (x.F.D (t • a) v) = x.F.D (t • b) (U (-s) v) := by
  intro ρ hρ hsmall hΔ h₁ h₂ d P Q V
  let K₀ := stationPulseJet A D
  let K₁ := stationPulseJet A E + stationPulseBend A D
  obtain ⟨h₀,h₁',_,_,b₀,b₁,L,hL,hmove,hRank,hfit⟩ :=
    stationPulseTransport_rank A B D E hA hB hd he hM hω ha hb hD hE s hρ hsmall hΔ h₁ h₂
  obtain ⟨r₀,r₁,_⟩ := stationPulseRank A D E
  have hC : 0 ≤ stationPulseTransportCost M := by
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    unfold stationPulseTransportCost
    positivity
  obtain ⟨K,N,hK,hN,hscale,_,hcoeff,rK,rN,bN⟩ :=
    stationPulseCoefficient_split K₀ K₁ L h₀ h₁' hL r₀ r₁ hRank hC hω s hfit
  obtain ⟨hP,_,rP,bP⟩ := stationPulseCoefficient_data K₀ h₀
  obtain ⟨hQ,_,rQ,bQ⟩ := stationPulseCoefficient_data K₁ h₁'
  obtain ⟨hY,_,rY,bY⟩ := stationPulseCoefficient_data N hN
  refine ⟨hP,hQ,rP.trans r₀,rQ.trans r₁,bP.trans (by gcongr),bQ.trans (by gcongr),
    stationPulseCoefficient N,hY,rY.trans rN,bY.trans (by gcongr),?_⟩
  intro X
  have hx : X = stationPulseCoefficient K := hcoeff.symm
  rw [hx]
  obtain ⟨hX,_,rX,_⟩ := stationPulseCoefficient_data K hK
  obtain ⟨G,U,hU,hcore,hA',hu⟩ := stationMomentMotion S hs w f hf T R h hr K hK
  refine ⟨hX,rX.trans rK,G,U,hU,hcore,hA',fun j => hu s (A.col j) (B.col j) ?_⟩
  rw [hscale,← hmove]
  rfl

end QG.Scalar.Measurements.Stations
