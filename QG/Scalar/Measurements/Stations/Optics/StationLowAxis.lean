import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveLow
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart

/-! A regular axis representative for the signed low modes in the conformal chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The low field extends to the axis and agrees locally with the signed field at positive radius. -/
theorem StationProbeChart.lowAxis {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b d t B : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} (hχ : Completion χ) (hz : Seed c χ θ z)
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) (L : SeedMasterLowChart P)
    (hMap : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → Q p ∈ L.U ×ˢ L.I) :
    let D := P.realize hχ hz
    Canonical.Null.Strict D B true →
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics)
        (j : ModeIndex), j.degree < 2 →
        ∃ Y : QuotientPoint → ℝ,
          (∀ s ∈ Icc t d, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) ∧
          ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
            Y =ᶠ[𝓝 p] (V.wave true H j) ∘ Q := by
  intro D hStrict J R A hR hA V H j hj
  obtain ⟨F, hReg, hFactor⟩ := (P.seedMaster_waveLow hχ hz hStrict L hR hA V H j hj).2.1
  let Y₀ (q : QuotientPoint) := q.2 * F q
  refine ⟨Y₀ ∘ Q, ?_, ?_⟩
  · intro s hs
    obtain ⟨hQ, _, hZero⟩ := h.axis s hs
    have hU : (Q (s,0)).1 ∈ L.U :=
      (hMap (s,0) hs.1 (by simpa using hs.2) le_rfl).1
    have hAxis : Q (s,0) = ((Q (s,0)).1,0) := Prod.ext rfl hZero
    have hY₀ : ContDiffAt ℝ 1 Y₀ (Q (s,0)) := by
      rw [hAxis]
      exact contDiffAt_snd.mul (hReg _ hU)
    exact ⟨hY₀.comp _ hQ, by simp [Y₀, hZero]⟩
  · intro p hp hd hr
    obtain ⟨hQ, _, hPos, _⟩ := h.interior p hp hd hr
    have hMem := hMap p hp hd hr.le
    have hIn : Q p ∈ L.positive := ⟨hMem.1, hMem.2, hPos⟩
    have hOpen : IsOpen L.positive := L.open_u.prod (L.open_i.inter isOpen_Ioi)
    have hGerm : Y₀ =ᶠ[𝓝 (Q p)] V.wave true H j :=
      (hOpen.eventually_mem hIn).mono fun q hq => (hFactor q hq).symm
    exact hGerm.comp_tendsto hQ.continuousAt

end QG.Scalar.Measurements.Stations
