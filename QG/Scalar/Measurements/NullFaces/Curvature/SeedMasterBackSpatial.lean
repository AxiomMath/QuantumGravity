import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadial
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackScalar
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShape
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransport

/-! The Euler equation of one reconstructed harmonic from its time rows. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The spatial and scalar equations of a single reconstructed harmonic,
together with its time-row implication, give the Euler equation on each ray
over the open patch. -/
theorem metric_euler_of_time (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex) (positive : Bool)
    (U : Set QuotientPoint) (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (hv : ∀ a ∈ U, v.SmoothAt a)
    (hRow : ∀ a ∈ U, if j.type = .odd then v.OddAt (P.realize hχ hz) (angular j) a
      else v.EvenAt P positive j a)
    (hFlat : ∀ a ∈ U, positive = false → j.degree < 2 → (P.realize hχ hz).φ =ᶠ[𝓝 a] 0)
    (hTime : ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      let T := seedMasterBackResidual (P.realize hχ hz) (v.metric P H j) O (facePastArealPole a.1 a.2)
      T 0 1 = 0 → T 1 2 = 0 → T 1 3 = 0 → T 0 0 = 0 ∧ T 0 2 = 0 ∧ T 0 3 = 0) :
    let D := P.realize hχ hz
    ∀ q ∈ seedMasterRayImage P U,
      let W := v.metric P H j
      HasDerivAt (fun t : ℝ => fieldEq c (D.g + t • W.1) (D.field + t • W.2) q) 0 0 := by
  intro D
  let W := v.metric P H j
  let S := seedMasterRayImage P U
  have hPhysical (q : Four) (hq : q ∈ S) :
      (ContDiffAt ℝ ∞ W.1 q ∧ ContDiffAt ℝ ∞ W.2 q) ∧
        (W.1 q).IsSymm ∧ scalarWaveVariation D.g W.1 D.field W.2 q = 0 := by
    obtain ⟨a, ha, n, hn, rfl⟩ : ∃ a ∈ U, ∃ n : Space3, ‖n‖ = 1 ∧ q = radialMap D.q a n := hq
    have hNearU : ∀ᶠ a' in 𝓝 a, a' ∈ U := hU.mem_nhds ha
    have hNear : ∀ᶠ a' in 𝓝 a, v.SmoothAt a' := hNearU.mono fun _ ha' => hv _ ha'
    exact ⟨v.metric_smoothAt P hχ hz H j (hPatch ha) hn (hv a ha),
      v.metric_symmetric P hχ hz H j (hPatch ha) hn,
      v.metric_scalarWaveVariation P hχ hz H j positive (hPatch ha) hn hNear (hRow a ha)⟩
  have hm : ContDiffOn ℝ ∞ W.1 S := fun q hq => (hPhysical q hq).1.1.contDiffWithinAt
  have hψ : ContDiffOn ℝ ∞ W.2 S := fun q hq => (hPhysical q hq).1.2.contDiffWithinAt
  have hms (q : Four) (hq : q ∈ S) : (W.1 q).IsSymm := (hPhysical q hq).2.1
  have hWave (q : Four) (hq : q ∈ S) : scalarWaveVariation D.g W.1 D.field W.2 q = 0 :=
    (hPhysical q hq).2.2
  have hPole (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint) (ha : a ∈ U) :
      let T := seedMasterBackResidual D W O (facePastArealPole a.1 a.2)
      ∀ i j : Index, i ≠ 0 → j ≠ 0 → T i j = 0 := by
    intro T i l hi hl
    have hRadial : T 1 1 = 0 ∧ T 1 2 = 0 ∧ T 1 3 = 0 ∧ T 2 2 + T 3 3 = 0 :=
      v.metric_radialTrace_zero P hχ hz H j O positive (hPatch ha) (hv a ha) (hRow a ha) (hFlat a ha)
    have hShape : T 2 3 = 0 ∧ T 2 2 = T 3 3 :=
      v.metric_traceFreeAngularEinstein P hχ hz positive H j O (hPatch ha) (hv a ha) (hRow a ha)
    obtain ⟨h11,h12,h13,hTrace⟩ := hRadial
    obtain ⟨h23,hDiag⟩ := hShape
    have h22 : T 2 2 = 0 := by linarith only [hTrace,hDiag]
    have h33 : T 3 3 = 0 := hDiag.symm.trans h22
    have hSym : T.IsSymm := P.seedMaster_backTransport_symm hχ hz hU hPatch W hm hψ hms O a ha
    have h21 := (hSym.apply 1 2).trans h12
    have h31 := (hSym.apply 1 3).trans h13
    have h32 := (hSym.apply 2 3).trans h23
    fin_cases i <;> fin_cases l <;> first | exact (hi rfl).elim | exact (hl rfl).elim | assumption
  refine P.seedMaster_backTransport_euler hχ hz hU hPatch W hm hψ hms hPole hWave ?_
  intro O a ha p h01 i
  have h12 := hPole O a ha 1 2 (by decide) (by decide)
  have h13 := hPole O a ha 1 3 (by decide) (by decide)
  obtain ⟨h00,h02,h03⟩ := hTime O a ha h01 h12 h13
  fin_cases i <;> assumption

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
