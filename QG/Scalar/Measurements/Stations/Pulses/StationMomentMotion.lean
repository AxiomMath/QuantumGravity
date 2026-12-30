import QG.Scalar.Measurements.Stations.Pulses.StationMomentOrdinary
import QG.Scalar.Measurements.Stations.Pulses.StationMomentDynamics
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCoefficient

/-! Exact ordinary Weyl lines for a real symplectic logarithm on a finite chart. -/

noncomputable section
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Canonical.StationFlags

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

/-- The quadratic group acts at time −s on the Weyl labels by exp(sK).
The core and the action there use the same R as the moment estimates. -/
theorem stationMomentMotion (S : Sectors x.H) (hs : x.F.D = S.displacement)
    (w : Field x) (f : AxisIndex ι → Amp) (hf : ∀ i, Amplitude (f i))
    (T : Columns x.H (ι → ℕ)) (R : AxisIndex ι → Module.End ℂ x.H.E)
    (h : StationMomentLadder (fun n => T.V n) R)
    (hr : ∀ i v, v ∈ stationMomentCore (fun n => T.V n) →
      Graph (w.freeΦ (Real.sqrt 2 • f i)).operator v (R i v))
    (K : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (hk : symplecticAdjoint K = -K) :
    let E := stationMomentCore (fun n => T.V n)
    let M := stationPulseCoefficient K
    ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H), Stone G U ∧
      IsGraphCore G.operator (E : Set x.H.E) ∧
      (∀ v ∈ E, Graph G.operator v (stationMomentRaw R M v)) ∧
      ∀ (s : ℝ) (p q : AxisIndex ι → ℝ), NormedSpace.exp (s • K) *ᵥ p = q →
      ∀ {a b : Amp}, Amplitude a → Amplitude b →
      a =ᵐ[volume] ∑ i, p i • f i → b =ᵐ[volume] ∑ i, q i • f i →
      (∀ v z, Graph (w.freeΦ a).operator v z →
        Graph (w.freeΦ b).operator (U (-s) v) (U (-s) z)) ∧
      ∀ (t : ℝ) v, U (-s) (x.F.D (t • a) v) = x.F.D (t • b) (U (-s) v) := by
  intro E M
  have hsym (i : AxisIndex ι) (v : x.H.E) (hv : v ∈ E) (z : x.H.E) (hz : z ∈ E) :
      ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ :=
    symmetricPair (realSymmetric _ (f := id) measurable_id) (hr i v hv) (hr i z hz)
  obtain ⟨hM,hK,_⟩ := stationPulseCoefficient_data K hk
  obtain ⟨G,U,hu,hcore,hA,hmove⟩ := stationMomentDynamics T R h hsym M hM
  refine ⟨G,U,hu,hcore,hA,?_⟩
  intro s p q he a b ha hb hp hq
  let r := (Real.sqrt 2)⁻¹
  have hlabel (v : x.H.E) (hv : v ∈ E) :=
    stationMomentLabel_graph S hs w f hf R v (fun i => hr i v hv)
  have hchange :
      NormedSpace.exp ((-s) • ((-4:ℝ) • (M * symplecticMatrix ι))) *ᵥ (r • p) = r • q := by
    change (-4:ℝ) • (M * symplecticMatrix ι) = -K at hK
    rw [hK,neg_smul,smul_neg,neg_neg,Matrix.mulVec_smul,he]
  apply hmove (r • p) (-s) (w.ordinary a ha) (w.ordinary b hb)
    (fun v hv => hlabel v hv p ha hp)
  intro v hv
  rw [hchange]
  exact hlabel v hv q hb hq

end QG.Scalar.Measurements.Stations
