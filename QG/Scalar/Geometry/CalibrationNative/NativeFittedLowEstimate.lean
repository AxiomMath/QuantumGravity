import QG.Scalar.Geometry.CalibrationNative.NativeIntegratedLowSlope

/-! The signed native low-energy residual with its physical translation price. -/

noncomputable section

open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Fields

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

/-- A retained low scalar test changes the signed native slope by at
most the local residual price times the original probe fourth moment,
divided by a positive stage constant. The fourth moment is integrated
on physical translation space. The compact extension and the signed
fit are used on their common germ. -/
theorem regularNativeEnergySymbol_low_retained_slope_le {s : Schedule} {j : ℕ}
    (S : Stage s j) (b : Fits) (hValid : S.valid)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (F : Amp → ℝ) {z : Amp} (hz : Amplitude z) (hTube : S.onTube z) :
    ∃ D > (0 : ℝ), ∀ {v : Amp}, Amplitude v → ∀ {ρ : ℝ}, 0 ≤ ρ →
      (∀ k, ρ < ‖k‖ → v k = 0) →
      (∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0) →
      ∀ (c : EuclideanSpace ℂ (Fin S.modes.d) → ℝ), ContDiff ℝ 1 c →
      (∀ p, regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe) p ≤
        S.edge → c p = 0) →
      ∀ {C : ℝ}, 0 ≤ C →
      let E := regularEnergyNativeFree S
      let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
      let w (τ : ℝ) := z + τ • v
      let Z (τ : ℝ) (x : Space3) := DS.translate x (w τ)
      let P (τ : ℝ) (x : Space3) := S.project (Z τ x)
      let a (τ : ℝ) (x : Space3) := regularEnergyProbePower S.probe (Z τ x)
      let label (τ : ℝ) (x : Space3) :=
        WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (Z τ x))
      let K := ∫ x : Space3, (regularEnergyProbePower S.probe (DS.translate x z))^2
      (∀ δ > (0 : ℝ), ∀ᶠ τ in 𝓝 0, Amplitude (w τ) ∧
        lpNorm (fun k => w τ k sc - w 0 k sc) 2 volume < δ) →
      ContDiffAt ℝ 1 (E ∘ w) 0 →
      ContDiff ℝ 1 (fun p : ℝ × Space3 => a p.1 p.2) →
      ContDiff ℝ 1 (fun p : ℝ × Space3 => label p.1 p.2) →
      (∀ᶠ τ in 𝓝 0, ∀ x, a τ x ^ 2 * c (label τ x) = a τ x ^ 2 * Q (P τ x)) →
      ((fun τ : ℝ => b.energy j (w τ)) =ᶠ[𝓝 0]
        fun τ => regularNativeEnergySymbol S.probe E Q S.project (w τ)) →
      (∀ x, S.edge < regularEnergyProbePower S.probe (S.project (DS.translate x z)) →
        |deriv (fun τ => F (P τ x) - E (P τ x)) 0| ≤ C) →
      ∃ d : ℝ, HasDerivAt (fun τ => b.energy j (w τ)) d 0 ∧
        |d - deriv (E ∘ w) 0| ≤ C / D * K := by
  obtain ⟨D, hD, hInt⟩ := stage_integrated_low_slope_le S hValid hz hTube.2.1
  refine ⟨D, hD, ?_⟩
  intro v hv ρ hρ hLow hProbe c hc hZero C hC E Q w Z P a label K
    hZ hFree hPower hLabel hExtension hSigned hLocal
  obtain ⟨H, hDeriv⟩ := regularNativeEnergySymbol_low_retained_hasDerivAt S b hInstalled
    F hz hv hρ hLow hProbe c hc hZero hZ hFree hPower hLabel hExtension hSigned
  let W (x : Space3) :=
    let p := S.project (DS.translate x z)
    let α := regularEnergyProbePower S.probe p
    (regularEnergyProbePower S.probe (DS.translate x z))^2 *
      (S.cutoff α / α^2) / regularEnergyNormalization S.probe S.cutoff p
  let L (x : Space3) := deriv (fun τ => F (P τ x) - E (P τ x)) 0
  let I := ∫ x in closedBall (0 : Space3) H, W x * L x
  refine ⟨_, hDeriv, ?_⟩
  rw [add_sub_cancel_left]
  simp only [zero_smul, add_zero]
  change |I| ≤ C / D * K
  have hBound : |I| ≤ C / D * ∫ x in closedBall (0 : Space3) H,
      (regularEnergyProbePower S.probe (DS.translate x z))^2 :=
    hInt _ measurableSet_closedBall hC L (fun x _ hx => hLocal x hx)
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC hD.le))
  exact setIntegral_le_integral
    (by simpa only [regularEnergyProbePower_eq_stage] using
      NativeProbeRegularity.integrable_native_probe_square S hz)
    (.of_forall fun x => sq_nonneg _)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
