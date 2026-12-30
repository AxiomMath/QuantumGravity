import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJetsIntegral
import QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates
import QG.Scalar.Geometry.CalibrationNative.NativeStageDifferentiation

/-! Differentiation of the literal native spatial integral through its compact symbol. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
  QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.NativeStageDifferentiation
open ScalarModel.BH (Schedule units)

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- The exact native spatial fit is a smooth free term plus the compact spatial integral on
the parameter germ. The scalar L² neighborhood bounds the active translated probes
uniformly. -/
theorem regularEnergyPreparedScalar_native_integrated_jets
    {s : Schedule} {j : ℕ} (S : Stage s j) (F E : Amp → ℝ)
    (b : EuclideanSpace ℂ (Fin S.modes.d) → ℝ)
    (z : ℝ → Amp) (n : ℕ) (hZ₀ : Amplitude (z 0))
    (hZ : ∀ δ > (0 : ℝ), ∀ᶠ τ in 𝓝 0, Amplitude (z τ) ∧
      lpNorm (fun k => z τ k sc - z 0 k sc) 2 volume < δ)
    (hb : ContDiff ℝ n b)
    (hZero : ∀ p, regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe) p ≤ S.edge →
      b p = 0)
    (hFree : ContDiffAt ℝ n (E ∘ z) 0) :
    let outPower (p : ℝ × Space3) := regularEnergyProbePower S.probe (DS.translate p.2 (z p.1))
    let label (p : ℝ × Space3) : EuclideanSpace ℂ (Fin S.modes.d) :=
      WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate p.2 (z p.1)))
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    let fitted (τ : ℝ) := regularNativeEnergySymbol S.probe E Q S.project (z τ)
    ContDiff ℝ n outPower → ContDiff ℝ n label →
    (∀ᶠ τ in 𝓝 0, E (z τ) + (∫ u : Space3, outPower (τ,u) ^ 2 * b (label (τ,u))) = fitted τ) →
    ∃ R : ℝ,
      let I := compactIntegral (closedBall (0 : Space3) R) (fun p => outPower p ^ 2 * b (label p))
      ContDiffAt ℝ n fitted 0 ∧ (fitted =ᶠ[𝓝 0] fun τ => E (z τ) + I τ) ∧
      (fun i : Fin (n+1) => rayCoeff i.val fitted) =
        (fun i : Fin (n+1) => rayCoeff i.val (fun τ => E (z τ) + I τ)) := by
  intro outPower label Q fitted hPower hLabel hAgree
  obtain ⟨δ,hδ,R,hUniform⟩ := stage_active_projected_bounded_near S hZ₀
  let I := compactIntegral (closedBall (0 : Space3) R) (fun p => outPower p ^ 2 * b (label p))
  have hSmooth : ContDiff ℝ n I :=
    compactIntegral_contDiff (isCompact_closedBall (0 : Space3) R) n
      ((hPower.pow 2).mul (hb.comp hLabel))
  have hFit : fitted =ᶠ[𝓝 0] fun τ => E (z τ) + I τ := by
    filter_upwards [hZ δ hδ,hAgree] with τ hτ hA
    have hI : (∫ u : Space3, outPower (τ,u) ^ 2 * b (label (τ,u))) = I τ := by
      rw [show I τ = ∫ u in closedBall (0 : Space3) R, outPower (τ,u) ^ 2 * b (label (τ,u))
        from rfl]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      have hInactive : regularEnergyProbePower S.probe (S.project (DS.translate u (z τ))) ≤ S.edge := by
        apply not_lt.mp
        intro h
        rw [regularEnergyProbePower_eq_stage] at h
        exact hu (hUniform (z τ) hτ.1 hτ.2 u h)
      have hB : b (label (τ,u)) = 0 := by
        apply hZero
        change regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe)
          (WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate u (z τ)))) ≤ S.edge
        rwa [regularEnergyMeshLocal_at_label]
      rw [hB,mul_zero]
    change fitted τ = E (z τ) + I τ
    exact hA.symm.trans (congrArg (E (z τ) + ·) hI)
  exact ⟨R,(hFree.add hSmooth.contDiffAt).congr_of_eventuallyEq hFit,
    hFit,funext fun i => rayCoeff_congr i.val hFit⟩

end QG.Scalar.Fields
