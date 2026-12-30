import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveHigh
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart

/-! A regular axis representative of the signed high polar pair in the conformal chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The high polar field extends to the axis and agrees locally with the signed field at positive radius. -/
theorem StationProbeChart.polarAxis {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b d t : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} (hχ : Completion χ) (hz : Seed c χ θ z)
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics)
        {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
        let j := seedMasterHighPair hl m
        let T := fun q i => V.wave positive H (j i) q
        ∃ Y : QuotientPoint → Duo,
          (∀ s ∈ Icc t d, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) ∧
          ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
            Y =ᶠ[𝓝 p] T ∘ Q := by
  intro D J R A hR hA V positive H l hl m j T
  have hFactors := (P.seedMaster_waveHigh hχ hz hR hA V positive H hl m).2.1
  choose F hReg hFactor using hFactors
  let Y₀ (q : QuotientPoint) (i : Fin 2) := q.2 * F i q
  refine ⟨Y₀ ∘ Q, ?_, ?_⟩
  · intro s hs
    obtain ⟨hQ, hU, hZero⟩ := h.axis s hs
    have hAxis : Q (s,0) = ((Q (s,0)).1,0) := Prod.ext rfl hZero
    have hY₀ : ContDiffAt ℝ 1 Y₀ (Q (s,0)) := by
      rw [hAxis]
      exact contDiffAt_pi.mpr fun i => contDiffAt_snd.mul (hReg i _ hU)
    exact ⟨hY₀.comp _ hQ, funext fun i => by simp [Y₀, hZero]⟩
  · intro p hp hd hr
    obtain ⟨hQ, hMem, hPos, _⟩ := h.interior p hp hd hr
    have hPatch : Q p ∈ D.patch := ⟨hMem.1, hMem.2, hPos⟩
    have hGerm : Y₀ =ᶠ[𝓝 (Q p)] T :=
      (D.chart.1.eventually_mem hPatch).mono fun q hq => funext fun i => (hFactor i q hq).symm
    exact hGerm.comp_tendsto hQ.continuousAt

end QG.Scalar.Measurements.Stations
