import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJetsAverage
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Selected scalar derivatives of the native fit, with all finite
coefficients evaluated on the same compact translation aperture. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry.NativeStageDifferentiation
open ScalarModel.BH (Schedule units)
open QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open private partialFirst_contDiff from QG.Scalar.Geometry.CalibrationNative.NativeStageDifferentiation

private def parameterDeriv (F : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ :=
  partialFirst F p 1

private theorem parameterDeriv_eq (F : ℝ × Space3 → ℝ)
    (hF : Differentiable ℝ F) (p : ℝ × Space3) :
    parameterDeriv F p = deriv (fun τ => F (τ, p.2)) p.1 := by
  exact (((hF p).hasFDerivAt.comp p.1
    (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt.deriv).symm

private theorem compactIntegral_deriv {K : Set Space3} (hK : IsCompact K)
    {F : ℝ × Space3 → ℝ} (hF : ContDiff ℝ 1 F) :
    deriv (compactIntegral K F) = compactIntegral K (parameterDeriv F) := by
  funext τ
  rw [(compactIntegral_hasFDerivAt hF hK τ).hasDerivAt.deriv]
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hC : Continuous (fun u => partialFirst F (τ,u)) :=
    (partialFirst_contDiff (k := 0) (by simpa using hF)).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact (ev.integral_comp_comm (hC.continuousOn.integrableOn_compact hK)).symm

/-- The genuine finite derivatives commute with the very same compact
Lebesgue integral, and can be evaluated by ordinary scalar derivatives
at every spatial translation. -/
theorem regularEnergy_compactIntegral_iteratedDeriv {K : Set Space3} (hK : IsCompact K)
    (k : ℕ) {F : ℝ × Space3 → ℝ} (hF : ContDiff ℝ k F) (τ : ℝ) :
    iteratedDeriv k (compactIntegral K F) τ =
      ∫ u in K, iteratedDeriv k (fun q => F (q, u)) τ := by
  induction k generalizing F τ with
  | zero => simp [compactIntegral, iteratedDeriv_zero]
  | succ k ih =>
    have hF' : ContDiff ℝ ((k : ℕ∞) + 1) F := by exact_mod_cast hF
    have h₁ : ContDiff ℝ 1 F := hF'.of_le (by
      exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hP : ContDiff ℝ k (parameterDeriv F) :=
      (partialFirst_contDiff hF').clm_apply contDiff_const
    rw [iteratedDeriv_succ', compactIntegral_deriv hK h₁, ih hP]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      have heq : (fun q => parameterDeriv F (q,u)) = deriv (fun q => F (q,u)) := by
        funext q
        exact parameterDeriv_eq F (h₁.differentiable one_ne_zero) (q,u)
      dsimp only
      rw [heq, iteratedDeriv_succ']

/-- The selected fit's finite coefficients are the free coefficients plus
the integral of the actual translated integrand coefficients. In particular
order one gives the derivative of the selected fit at the entrance. -/
theorem regularEnergyPreparedScalar_native_integrated_coefficients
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
    let label (p : ℝ × Space3) :=
      WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate p.2 (z p.1)))
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    let fitted (τ : ℝ) := regularNativeEnergySymbol S.probe E Q S.project (z τ)
    ContDiff ℝ n outPower → ContDiff ℝ n label →
    (∀ᶠ τ in 𝓝 0, E (z τ) + (∫ u : Space3, outPower (τ,u) ^ 2 * b (label (τ,u))) = fitted τ) →
    ∃ R : ℝ, ContDiffAt ℝ n fitted 0 ∧ ∀ k ≤ n,
      rayCoeff k fitted = rayCoeff k (E ∘ z) +
        ∫ u in closedBall (0 : Space3) R, rayCoeff k (fun τ => outPower (τ,u) ^ 2 * b (label (τ,u))) := by
  intro outPower label Q fitted hPower hLabel hAgree
  obtain ⟨R,hSmooth,hGerm,_⟩ := regularEnergyPreparedScalar_native_integrated_jets
    S F E b z n hZ₀ hZ hb hZero hFree hPower hLabel hAgree
  let K := closedBall (0 : Space3) R
  let integrand (p : ℝ × Space3) := outPower p ^ 2 * b (label p)
  have hC : ContDiff ℝ n integrand := (hPower.pow 2).mul (hb.comp hLabel)
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨R,hSmooth,?_⟩
  intro k hk
  have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hI := regularEnergy_compactIntegral_iteratedDeriv hK k (hC.of_le hn) 0
  have hId : ContDiffAt ℝ k (compactIntegral K integrand) 0 :=
    (compactIntegral_contDiff hK k (hC.of_le hn)).contDiffAt
  rw [rayCoeff_congr k hGerm]
  change rayCoeff k (fun τ => (E ∘ z) τ + compactIntegral K integrand τ) = _
  simp only [rayCoeff, iteratedDeriv_fun_add (hFree.of_le hn) hId, add_div, hI, integral_div]
  rfl


variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A single compact symbol gives the genuine first derivative and every
finite coefficient of the actual selected spatial fit on the prepared
scalar aperture. Coverage is required for the active translated labels
and uses the positive normalizer of the stage probes. -/
theorem regularEnergyPreparedScalar_selected_integrated_coefficients
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) :
    ∃ e > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi), L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 →
      ∀ (x : Space3) {K : Set (EuclideanSpace ℂ (Fin S.modes.d))}, IsCompact K →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let Y (p : EuclideanSpace ℂ (Fin S.modes.d)) :=
        DS.translate x (dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector p))))
      let selected (y : Amp) := shiftAuxFields x (A.solve t (DS.translate x y))
      let F (z : Amp) := Energy.action units (prepare z) 0 (dilatedSolve L selected (prepare z))
      let E := regularEnergyNativeFree S
      let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
      (∀ p ∈ K, xNorm 6 (Y p - A.y t) < e ∧
        0 < normalization S.probe S.cutoff (S.project (S.modes.vector p))) →
      ∃ b : EuclideanSpace ℂ (Fin S.modes.d) → ℝ,
        ContDiff ℝ n b ∧ HasCompactSupport b ∧
        ∀ z : ℝ → Amp, Amplitude (z 0) →
        (∀ δ > (0 : ℝ), ∀ᶠ τ in 𝓝 0, Amplitude (z τ) ∧
          lpNorm (fun k => z τ k sc - z 0 k sc) 2 volume < δ) →
        let outPower (p : ℝ × Space3) := regularEnergyProbePower S.probe (DS.translate p.2 (z p.1))
        let label (p : ℝ × Space3) :=
          WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate p.2 (z p.1)))
        let fitted (τ : ℝ) := regularNativeEnergySymbol S.probe E Q S.project (z τ)
        ContDiffAt ℝ n (E ∘ z) 0 → ContDiff ℝ n outPower → ContDiff ℝ n label →
        (∀ᶠ τ in 𝓝 0, ∀ u : Space3,
          S.edge < regularEnergyProbePower S.probe (S.project (DS.translate u (z τ))) →
          label (τ,u) ∈ K ∧ ScalarOnly (Y (label (τ,u)))) →
        ∃ R : ℝ,
          let I (u : Space3) (τ : ℝ) := outPower (τ,u) ^ 2 * b (label (τ,u))
          ContDiffAt ℝ n fitted 0 ∧
          (∀ k ≤ n, rayCoeff k fitted = rayCoeff k (E ∘ z) +
            ∫ u in closedBall (0 : Space3) R, rayCoeff k (I u)) ∧
          (1 ≤ n → deriv fitted 0 = deriv (E ∘ z) 0 +
            ∫ u in closedBall (0 : Space3) R, deriv (I u) 0) := by
  obtain ⟨e,he,hCompact⟩ := regularEnergyPreparedScalar_native_compact_symbol A t hC hd chart n
  refine ⟨e,he,?_⟩
  intro s j S lo hi L D hScale x K hK prepare Y selected F E Q hKData
  have hKData' (p : EuclideanSpace ℂ (Fin S.modes.d)) (hp : p ∈ K) :
      xNorm 6 (Y p - A.y t) < e ∧
        0 < regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) p := by
    obtain ⟨hNear,hPos⟩ := hKData p hp
    refine ⟨hNear,?_⟩
    change 0 < regularEnergyNormalization S.probe S.cutoff (S.project (S.modes.vector p))
    rwa [regularEnergyNormalization_eq_stage]
  obtain ⟨b,hb,hbc,hZero,_,hAgree⟩ := hCompact S D hScale x hK hKData'
  refine ⟨b,hb,hbc,?_⟩
  intro z hZ₀ hZ outPower label fitted hFree hPower hLabel hCover
  have hEvent : ∀ᶠ τ in 𝓝 0, E (z τ) +
      (∫ u : Space3, outPower (τ,u) ^ 2 * b (label (τ,u))) = fitted τ := by
    filter_upwards [hCover] with τ hτ
    exact hAgree (z τ) hτ
  obtain ⟨R,hSmooth,hCoeff⟩ := regularEnergyPreparedScalar_native_integrated_coefficients
    S F E b z n hZ₀ hZ hb hZero hFree hPower hLabel hEvent
  exact ⟨R,hSmooth,hCoeff,fun hn => by simpa only [rayCoeff_one] using hCoeff 1 hn⟩

end QG.Scalar.Fields
