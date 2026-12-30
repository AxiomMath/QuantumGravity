import QG.Scalar.Scattering.DatedPackets.DatedRowLimit
import QG.Scalar.Scattering.DatedPackets.DatedTensorRow
import QG.Scalar.Scattering.DatedPackets.DatedTensorContinuity
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar

/-! Continuity of both complete dated rows on Cartesian packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private physicalTensorPair_qmp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar

/-- At a fixed spin, the scalar row preserves almost-everywhere equality
and takes componentwise almost-everywhere convergence to the output shell. -/
theorem datedScalarRow_continuous (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : Fin 2 → MarkKind) {r R : ℝ} (s : Spins 3) :
    DatedRow r R (fun G k => datedScalarRow c cut D L τ j G k s) := by
  unfold datedScalarRow
  refine DatedRow.sum fun σ => DatedRow.sum fun π => ?_
  let p (k : Shell 3) : Shell 2 := ![k (π 0) + k (π 1), k (π 2)]
  let K (k : Shell 3) : ℂ :=
    2 * datedBoseFactor 2 2 * datedScalarFactor c cut D L τ (j (σ 0)) (k ∘ π) (s ∘ π)
  let i : Spins 2 := fun _ => sc
  have hp : Measure.QuasiMeasurePreserving p volume volume :=
    physicalTensorPair_qmp.comp (shell_perm_preserving π).quasiMeasurePreserving
  refine DatedRow.order σ (F := fun G k => K k * G (p k) i) ?_
  constructor
  · intro G H he
    filter_upwards [hp.ae he] with k hk
    rw [congrFun hk i]
  · intro G H _ _ z
    exact Eventually.of_forall fun k => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · intro G U _ hlim
    obtain ⟨_, _, hPoint⟩ := hlim i
    filter_upwards [hp.ae hPoint] with k hk
    exact tendsto_const_nhds.mul hk.2

/-- At a fixed spin, each oriented tensor branch obeys fibrewise
dominated convergence. The complete row is their finite sum. -/
theorem datedTensorRow_continuous (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : Fin 3 → MarkKind) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (s : Spins 2) :
    DatedRow r R (fun G q => datedTensorRow c cut D L τ j G q s) := by
  unfold datedTensorRow
  refine DatedRow.sum fun σ => DatedRow.sum fun π => DatedRow.sum fun rev =>
    DatedRow.sum fun a => DatedRow.sum fun d => ?_
  let α := datedJoinShear c j σ rev
  let β := datedJoinGap c
  refine DatedRow.order (datedJoinOrder σ rev)
    (F := datedTensorIntegral c cut D L τ (π 0) s α β a d) ?_
  constructor
  · intro G H he
    exact datedTensorIntegral_congr c cut D L τ (π 0) s α β a d he
  · intro G H hg hh z
    exact datedTensorIntegral_linear c cut D L τ (π 0) s α β a d hr hR
      hg.finite hg.band hh.finite hh.band z
  · intro G U hg hu
    exact datedTensorIntegral_limit c cut D L τ (π 0) s α β a d hr hR
      (fun l => (hg l).finite) (fun l => (hg l).band) hu

end QG.Scalar.Scattering
