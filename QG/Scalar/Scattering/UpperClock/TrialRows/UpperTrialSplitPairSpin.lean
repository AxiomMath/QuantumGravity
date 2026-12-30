import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinAdjoint

/-! Split-group decay through the finite active polarization sum. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private spectatorIncoming spectatorIncoming_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private splitPairRowEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRow

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "vol" j => (volume : Measure (Shell j))
local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "co" j => trialSpinComponentEquiv (τ.prod (vol j))
local notation "coord" j => PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Spins j => Lp ℂ 2 (τ.prod (vol j)))

section Multiplier

variable (ε η : Bool) {a b : (S × Space3) × Shell n → Space3} {ω : (S × Space3) × Shell n → ℝ}
variable (ha : Measurable a) (hb : Measurable b) (hω : Measurable ω)

/-- Apply the same scalar phase to each active spin, with the original
conserved spectator carrier left in the base measure. -/
def splitPairActiveSpinPhase (t : ℝ) : TrialActiveSpinL2 τ (n+2) →L[ℂ] TrialActiveSpinL2 τ (n+2) :=
  (co (n+2)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((coord (n+2)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun e =>
        ((splitPairRowPhase c τ ε η ha hb hω t : _ ≃ₗᵢ[ℂ] _).toLinearIsometry.toContinuousLinearMap).comp
          (PiLp.proj 2 _ e)).comp (co (n+2)).toLinearIsometry.toContinuousLinearMap))

omit [SFinite τ] in
private theorem splitPairActiveSpinPhase_component (t : ℝ) (u : TrialActiveSpinL2 τ (n+2))
    (d : Spins (n+2)) :
    (co (n+2)) (splitPairActiveSpinPhase c τ ε η ha hb hω t u) d =
      splitPairRowPhase c τ ε η ha hb hω t ((co (n+2)) u d) := by
  simp [splitPairActiveSpinPhase]

omit [SFinite τ] in
theorem splitPairActiveSpinPhase_norm (t : ℝ) (u : TrialActiveSpinL2 τ (n+2)) :
    ‖splitPairActiveSpinPhase c τ ε η ha hb hω t u‖ = ‖u‖ := by
  rw [← (co (n+2)).norm_map (splitPairActiveSpinPhase c τ ε η ha hb hω t u),
    ← (co (n+2)).norm_map u, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [splitPairActiveSpinPhase_component, LinearIsometryEquiv.norm_map]

/-- Componentwise identification with the literal phase in the input chart. -/
theorem splitPairActiveSpinPhase_ae (t : ℝ) (u : TrialActiveSpinL2 τ (n+2)) (d : Spins (n+2)) :
    (fun z => splitPairActiveSpinPhase c τ ε η ha hb hω t u (spectatorIncoming c z) d)
      =ᵐ[Measure.prod σ (Measure.prod (vol n) (volume : Measure Space3))]
      fun z => cis (-(t * splitPairRowEnergy ε η (a := a) (b := b) (ω := ω) z)) * u (spectatorIncoming c z) d := by
  have he := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving
  have ho := he.ae (trialSpinComponentEquiv_ae_eq (τ.prod (vol (n+2)))
    (splitPairActiveSpinPhase c τ ε η ha hb hω t u) d)
  have hi := he.ae (trialSpinComponentEquiv_ae_eq (τ.prod (vol (n+2))) u d)
  have hp := splitPairRowPhase_ae c τ ε η ha hb hω t ((co (n+2)) u d)
  filter_upwards [ho, hi, hp] with z hz hy hx
  change (co (n+2)) (splitPairActiveSpinPhase c τ ε η ha hb hω t u) d (spectatorIncoming c z) = _ at hz
  rw [splitPairActiveSpinPhase_component] at hz
  rw [← hz, hx, hy]

set_option maxHeartbeats 700000 in
theorem spatialTrialActiveSpinRow_splitPair_tendsto (ϑ : Cutoff)
    (hP : ∀ᵐ p ∂σ, ∀ᵐ x ∂(vol n), ε ≠ η → b (p,x) + a (p,x) ≠ 0)
    (u : TrialActiveSpinL2 τ (n+2)) :
    Tendsto (fun t => spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
      (splitPairActiveSpinPhase c τ ε η ha hb hω t u)) (cocompact ℝ) (𝓝 0) := by
  let T (t : ℝ) := spatialTrialSpinRow c τ hE hR hmK hC hK 0
    ((co (n+2)) (splitPairActiveSpinPhase c τ ε η ha hb hω t u))
  have h : Tendsto (fun t => (coord (m+1)) (T t)) (cocompact ℝ) (𝓝 ((coord (m+1)) 0)) := by
    apply tendsto_pi_nhds.mpr
    intro d
    change Tendsto (fun t => T t d) (cocompact ℝ) (𝓝 0)
    simp only [T, spatialTrialSpinRow_apply, splitPairActiveSpinPhase_component]
    simpa using tendsto_finsetSum Finset.univ (fun j _ =>
      spatialTrialSpectatorRow_splitPair_tendsto c τ hE hR (hmK d j) (hC d j) (hK d j)
        ε η ha hb hω ϑ hP ((co (n+2)) u j))
  have h' := ((coord (m+1)).symm.continuous.tendsto ((coord (m+1)) 0)).comp h
  have hT : Tendsto T (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h'
  have hf := ((co (m+1)).symm.continuous.tendsto 0).comp hT
  rw [map_zero] at hf
  exact hf.congr fun _ => rfl

end Multiplier

/-- In the reverse direction the split is on the new input. The exact
Hilbert adjoint is the same measured row with the transposed coefficient. -/
theorem spatialTrialActiveSpinRow_adjoint_splitPair_tendsto
    {L : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hmL : ∀ d e, Measurable (L d e)) (hCL : ∀ d e z, ‖L d e z‖ ≤ C)
    (hL : ∀ d e {z}, L d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (ϑ : Cutoff) (ε η : Bool)
    {a b : (S × Space3) × Shell m → Space3} {ω : (S × Space3) × Shell m → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hω : Measurable ω)
    (hP : ∀ᵐ p ∂σ, ∀ᵐ x ∂(vol m), ε ≠ η → b (p,x) + a (p,x) ≠ 0)
    (hmJ : ∀ d e, Measurable (trialReverseSpinKernel L d e))
    (hCJ : ∀ d e z, ‖trialReverseSpinKernel L d e z‖ ≤ C)
    (hJ : ∀ d e {z}, trialReverseSpinKernel L d e z ≠ 0 →
      (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R)) (v : TrialActiveSpinL2 τ (m+2)) :
    Tendsto (fun t => (spatialTrialActiveSpinRow c τ hE hR hmL hCL hL 0).adjoint
      (splitPairActiveSpinPhase c τ ε η ha hb hω t v)) (cocompact ℝ) (𝓝 0) := by
  rw [spatialTrialActiveSpinRow_adjoint c τ hE hR hmL hCL hL hmJ hCJ hJ]
  exact spatialTrialActiveSpinRow_splitPair_tendsto c τ hE hR hmJ hCJ hJ ε η ha hb hω ϑ hP v

end QG.Scalar.Scattering
