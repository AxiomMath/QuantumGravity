import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairDirect
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairLabel

/-! Split-group decay for the measured Cartesian spectator row. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellFrame
open private splitPairFibreEnergy_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairFibre
open private spectatorIncoming spectatorIncoming_preserving spectatorIncomingLp spectatorOutgoingLp
  spectatorDirect spectatorPairTotal spectatorEnergy spectatorCoefficient spectatorPairTotal_measurable
  spectatorEnergy_measurable spectatorCoefficient_measurable spectatorCoefficient_bound from
    QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private spatialTrialRowPrice_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow
open private lp_norm_sq spatialTrialDirectColumn_congr from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable (ε η : Bool) {a b : (S × Space3) × Shell n → Space3} {ω : (S × Space3) × Shell n → ℝ}
variable (ha : Measurable a) (hb : Measurable b) (hω : Measurable ω)

local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "μ" => (volume : Measure (Shell n))
local notation "ν" => (volume : Measure (Shell m))
local notation "μin" => Measure.prod μ (volume : Measure Space3)
local notation "μphys" => τ.prod (volume : Measure (Shell ((n+1)+1)))

private def splitPairRowEnergy (z : (S × Space3) × (Shell n × Space3)) : ℝ :=
  splitPairFibreEnergy ε η a b ω ((z.1,z.2.1),z.2.2)

include ha hb hω in
omit [SFinite τ] in
private theorem splitPairRowEnergy_measurable : Measurable (splitPairRowEnergy ε η (a := a) (b := b) (ω := ω)) :=
  (splitPairFibreEnergy_measurable ε η ha hb hω).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- Use precisely the conserved base, the retained incoming legs and the
last relative wave vector of the existing measure-preserving chart. -/
def splitPairRowPhase (t : ℝ) : Lp ℂ 2 μphys ≃ₗᵢ[ℂ] Lp ℂ 2 μphys :=
  trialPhaseIsometry μphys
    (((splitPairRowEnergy_measurable ε η ha hb hω).const_mul t).neg.comp
      (spectatorIncoming c (n := n)).symm.measurable)

theorem splitPairRowPhase_ae (t : ℝ) (u : Lp ℂ 2 μphys) :
    (fun z => splitPairRowPhase c τ ε η ha hb hω t u (spectatorIncoming c z)) =ᵐ[Measure.prod σ μin]
      fun z => cis (-(t * splitPairRowEnergy ε η (a := a) (b := b) (ω := ω) z)) * u (spectatorIncoming c z) := by
  let e := spectatorIncoming c (S := S) (n := n)
  let E := splitPairRowEnergy ε η (a := a) (b := b) (ω := ω)
  have h := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae
    (trialPhaseIsometry_ae μphys
      (((splitPairRowEnergy_measurable ε η ha hb hω).const_mul t).neg.comp e.symm.measurable) u)
  filter_upwards [h] with z hz
  change splitPairRowPhase c τ ε η ha hb hω t u (e z) =
    cis (-(t * E (e.symm (e z)))) * u (e z) at hz
  simpa only [e.symm_apply_apply] using hz

set_option maxHeartbeats 950000 in
/-- The actual zero-time subset row sends a split-group oscillating
input to zero in the original outgoing Cartesian Hilbert norm. -/
theorem spatialTrialSpectatorRow_splitPair_tendsto (ϑ : Cutoff)
    (hP : ∀ᵐ p ∂σ, ∀ᵐ x ∂μ, ε ≠ η → b (p,x) + a (p,x) ≠ 0) (u : Lp ℂ 2 μphys) :
    Tendsto (fun t => spatialTrialSpectatorRow c τ hE hR hmK hC hK 0
      (splitPairRowPhase c τ ε η ha hb hω t u)) (cocompact ℝ) (𝓝 0) := by
  let v := spectatorIncomingLp c τ u
  let h := Lp.aestronglyMeasurable v
  let g := h.mk v
  let A (t : ℝ) (z : (S × Space3) × (Shell n × Space3)) :=
    cis (-(t * splitPairRowEnergy ε η (a := a) (b := b) (ω := ω) z)) * g z
  let w (t : ℝ) := spectatorIncomingLp c τ (splitPairRowPhase c τ ε η ha hb hω t u)
  have hg : MemLp g 2 (Measure.prod σ μin) := (Lp.memLp v).ae_eq h.ae_eq_mk
  have hw (t : ℝ) : (w t : _ → ℂ) =ᵐ[Measure.prod σ μin] A t := by
    have he := spectatorIncoming_preserving c τ (n := n)
    have hw := Lp.coeFn_compMeasurePreserving (splitPairRowPhase c τ ε η ha hb hω t u) he
    have hv := Lp.coeFn_compMeasurePreserving u he
    filter_upwards [hw, splitPairRowPhase_ae c τ ε η ha hb hω t u, hv, h.ae_eq_mk] with z hz hφ hu hg
    change w t z = splitPairRowPhase c τ ε η ha hb hω t u (spectatorIncoming c z) at hz
    change v z = u (spectatorIncoming c z) at hu
    change v z = g z at hg
    rw [hz, hφ, ← hu, hg]
  let D := spectatorDirect c τ hE hR hmK hC hK 0
  have hlim := splitPairDirectColumn_normSq_tendsto σ μ ν ϑ ε η ha hb hω hP
    (spectatorPairTotal_measurable c) (spectatorEnergy_measurable hE)
    (spectatorCoefficient_measurable c hmK) h.stronglyMeasurable_mk.measurable hg
    (spectatorCoefficient_bound c τ hR hmK hC hK)
  have hnorm : Tendsto (fun t => ‖D (w t)‖^2) (cocompact ℝ) (𝓝 0) := by
    refine hlim.congr fun t => ?_
    rw [lp_norm_sq]
    have hr := spatialTrialDirectOperator_ae_eq σ μ ν (spectatorPairTotal_measurable c)
      (spectatorEnergy_measurable hE) (spectatorCoefficient_measurable c hmK)
      (spectatorCoefficient_bound c τ hR hmK hC hK) (spatialTrialRowPrice_nonneg m n R C) 0 (w t)
    have hj := spatialTrialDirectColumn_congr σ μ ν (P := spectatorPairTotal c)
      (ω := spectatorEnergy E) (K := spectatorCoefficient c K) (hw t) 0
    exact integral_congr_ae <| (hr.trans hj).symm.mono fun _ hz => congrArg (fun z : ℂ => ‖z‖^2) hz
  have hD : Tendsto (fun t => D (w t)) (cocompact ℝ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hs := (Real.continuous_sqrt.tendsto 0).comp hnorm
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun t => Real.sqrt_sq (norm_nonneg _)
  have hout := ((spectatorOutgoingLp c τ (m := m)).continuous.tendsto 0).comp hD
  rw [map_zero] at hout
  exact hout.congr fun _ => rfl

end QG.Scalar.Scattering
