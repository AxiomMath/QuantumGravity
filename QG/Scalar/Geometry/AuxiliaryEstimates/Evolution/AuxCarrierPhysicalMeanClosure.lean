import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices

/-! The weak-scale physical mean bound for the original uncompressed
reached forcing, given the ordinary envelope jets and the lifted angular
column on the same configuration. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

open private meanCoefficient exists_meanCoefficient_prices from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices

private abbrev EnvelopePoint := Space3 × ℝ

def envelopeLineD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EnvelopePoint → E) (p : EnvelopePoint) (i : Axis) : E :=
  fderiv ℝ F p (axis i, 0)

private theorem hasDerivAt_envelopeLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EnvelopePoint → E} {x : Space3} {θ r : ℝ} (i : Axis)
    (hF : DifferentiableAt ℝ F (x + r • axis i, θ)) :
    HasDerivAt (fun q => F (x + q • axis i, θ)) (envelopeLineD F (x + r • axis i, θ) i) r := by
  have hLine : HasDerivAt (fun q => (x + q • axis i, θ)) (axis i, 0) r := by
    have hSpace : HasDerivAt (fun q : ℝ => x + q • axis i) (axis i) r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).smul_const (axis i)).const_add x)
    exact hSpace.prodMk (hasDerivAt_const r θ)
  exact hF.hasFDerivAt.comp_hasDerivAt r hLine

private theorem contDiff_meanDensity {c : Constants} {δ K : ℝ}
    (hCoeff : ∀ z : ReducedComponent → ℝ, ‖z‖ < δ → ∀ k : ReducedCoefficient,
      ContDiffAt ℝ 2 (meanCoefficient c k) z ∧
        |meanCoefficient c k z| ≤ K ∧ ‖fderiv ℝ (meanCoefficient c k) z‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ (meanCoefficient c k)) z‖ ≤ K ∧
        |meanCoefficient c k z - meanCoefficient c k 0| ≤ K * ‖z‖)
    (j : ReducedComponent) (z xz : EnvelopePoint → ReducedComponent → ℝ)
    (w : EnvelopePoint → ReducedRate → ℝ) (m : EnvelopePoint → Axis → Index → ℝ)
    (hz : ContDiff ℝ 1 z) (hxz : ContDiff ℝ 1 xz) (hw : ContDiff ℝ 1 w) (hm : ContDiff ℝ 1 m)
    (hSmall : ∀ p, ‖z p‖ < δ) :
    ContDiff ℝ 1 (fun p => reducedMeanForcingDensity c (z p) j (w p) (m p) (xz p)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hA (a : Axis) (b : Index) :
      ContDiffAt ℝ 1 (fun q => reducedPrincipalPerturbation (z q) a b) p :=
    (((hCoeff (z p) (hSmall p) (.inl (a,b))).1).of_le (by decide)).comp p hz.contDiffAt
  have hB (i k : ReducedRate) :
      ContDiffAt ℝ 1 (fun q => reducedQuadratic c (z q) j i k) p :=
    (((hCoeff (z p) (hSmall p) (.inr (j,i,k))).1).of_le (by decide)).comp p hz.contDiffAt
  have hD (b : Index) :
      ContDiffAt ℝ 1 (fun q => fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) (z q)) p :=
    ((hCoeff (z p) (hSmall p) (.inl (2,b))).1.fderiv_right (m := 1) (by decide)).comp p hz.contDiffAt
  have hW k : ContDiffAt ℝ 1 (fun q => w q k) p :=
    contDiffAt_pi.mp hw.contDiffAt k
  have hM a b : ContDiffAt ℝ 1 (fun q => m q a b) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hm.contDiffAt a) b
  have hV : ContDiffAt ℝ 1 (fun q k => w q (((2 : Axis).succ),k) - xz q k) p :=
    contDiffAt_pi.mpr fun k => (hW _).sub (contDiffAt_pi.mp hxz.contDiffAt k)
  simp only [reducedMeanForcingDensity,reducedFlatForcing_eq]
  exact ((ContDiffAt.sum fun a _ =>
    ContDiffAt.sum fun b _ => (hA a b).mul (hM a b)).add
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
      (hB i k).mul ((hW i).mul (hW k)))).sub
    (ContDiffAt.sum fun b _ => ((hD b).clm_apply hV).mul (hW (b,j)))

/-- At fixed reached time, the unprojected forcing has the same
weak-scale phase-mean value and ordinary spatial gradient bounds.
The hypotheses on `m` are the first and second ordinary spatial rate
jets. `L` is the common envelope Sobolev price with `L² μ ≤ 1`.
The premises on the angular column may be supplied using gradient
compatibility with the discarded entrance tail. -/
theorem exists_carrierMeanReadout_value_and_gradient_of_envelopeJets (c : Constants) :
    ∃ δ K₀ : ℝ, 0 < δ ∧ 0 ≤ K₀ ∧
      ∀ (U : CylinderL2) (j : ReducedComponent) (x : Space3)
        (z xz : EnvelopePoint → ReducedComponent → ℝ)
        (w : EnvelopePoint → ReducedRate → ℝ) (m : EnvelopePoint → Axis → Index → ℝ)
        {μ L G W : ℝ},
      0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → 0 ≤ G → 0 ≤ W →
      eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure < (∞ : ℝ≥0∞) →
      ContDiff ℝ 1 z → ContDiff ℝ 1 xz → ContDiff ℝ 1 w → ContDiff ℝ 1 m →
      (∀ p, ‖z p‖ < δ) →
      (∀ y, (carrierMeanReadout (fun l k => U (l,k)) y).re =
        carrierPhaseMean (2 * Real.pi) (fun θ => reducedMeanForcingDensity c
          (z (y,θ)) j (w (y,θ)) (m (y,θ)) (xz (y,θ)))) →
      let V := fun (p : EnvelopePoint) k => w p (((2 : Axis).succ),k) - xz p k
      (∀ θ, ‖z (x,θ)‖ ≤ L * μ ^ 2) →
      (∀ θ i, ‖envelopeLineD z (x,θ) i‖ ≤ L * μ ^ 2) →
      (∀ θ k, |w (x,θ) k| ≤ G * μ) →
      (∀ θ i k, |envelopeLineD w (x,θ) i k| ≤ W) →
      (∀ θ a b, |m (x,θ) a b| ≤ W) →
      (∀ θ i a b, |envelopeLineD m (x,θ) i a b| ≤ L * μ) →
      (∀ θ, ‖V (x,θ)‖ ≤ G * μ) →
      (∀ θ i, ‖envelopeLineD V (x,θ) i‖ ≤ W + G * μ) →
      let K := max K₀ G
      let C := 3 * (12 * K + 9256 * K ^ 2 + 4632 * K ^ 3)
      |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W) ∧
        ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
          C * (μ ^ 2 + μ * W) := by
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hCoeff⟩ := exists_meanCoefficient_prices c
  obtain ⟨δ₂,K₂,hδ₂,hK₂,hPoint⟩ := exists_reducedMeanForcingDensity_value_and_deriv_le c
  refine ⟨min δ₁ δ₂,K₂,lt_min hδ₁ hδ₂,hK₂,?_⟩
  intro U j x z xz w m μ L G W hμ hL hScale hG hW hU hz hxz hw hm hSmall hMean
    V hZ hZd hWval hWder hMval hMder hV hVder K C
  let F (p : EnvelopePoint) := reducedMeanForcingDensity c (z p) j (w p) (m p) (xz p)
  have hF : ContDiff ℝ 1 F := contDiff_meanDensity hCoeff j z xz w m hz hxz hw hm
    (fun p => (hSmall p).trans_le (min_le_left _ _))
  let D (i : Axis) (p : ℝ × ℝ) := envelopeLineD F (x + p.1 • axis i, p.2) i
  have hD i : Continuous (D i) := by
    have hPath : Continuous (fun p : ℝ × ℝ => (x + p.1 • axis i, p.2)) := by fun_prop
    exact ((hF.continuous_fderiv one_ne_zero).comp hPath).clm_apply continuous_const
  have hDer (i : Axis) (r θ : ℝ) :
      HasDerivAt (fun q => F (x + q • axis i, θ)) (D i (r,θ)) r :=
    hasDerivAt_envelopeLine i (hF.differentiable one_ne_zero _)
  have hVdiff : ContDiff ℝ 1 V := by
    apply contDiff_pi.mpr
    intro k
    exact (contDiff_pi.mp hw _).sub (contDiff_pi.mp hxz k)
  let B := 12 * K + 9256 * K ^ 2 + 4632 * K ^ 3
  have hK : 0 ≤ K := hK₂.trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRows (θ : ℝ) (i : Axis) : |F (x,θ)| ≤ B * (μ^2 + μ*W) ∧
      |D i (0,θ)| ≤ B * (μ^2 + μ*W) := by
    have hx : x + (0 : ℝ) • axis i = x := by simp
    have hZl : HasDerivAt (fun r : ℝ => z (x + r • axis i, θ)) (envelopeLineD z (x,θ) i) 0 := by
      simpa only [hx] using hasDerivAt_envelopeLine (r := 0) i (hz.differentiable one_ne_zero (x+0 • axis i,θ))
    have hVl : HasDerivAt (fun r : ℝ => V (x + r • axis i, θ)) (envelopeLineD V (x,θ) i) 0 := by
      simpa only [hx] using hasDerivAt_envelopeLine (r := 0) i (hVdiff.differentiable one_ne_zero (x+0 • axis i,θ))
    have hWl := hasDerivAt_envelopeLine (r := 0) i (hw.differentiable one_ne_zero (x+0 • axis i,θ))
    have hMl := hasDerivAt_envelopeLine (r := 0) i (hm.differentiable one_ne_zero (x+0 • axis i,θ))
    obtain ⟨hValue,d,hd,hPrice⟩ := hPoint j 0
      (fun r => z (x+r • axis i,θ)) (fun r => xz (x+r • axis i,θ))
      (fun r => w (x+r • axis i,θ)) (fun r => m (x+r • axis i,θ))
      (envelopeLineD z (x,θ) i) (envelopeLineD V (x,θ) i)
      (envelopeLineD w (x,θ) i) (envelopeLineD m (x,θ) i) hμ hL hScale hG hW
      (by rw [hx]; exact (hSmall (x,θ)).trans_le (min_le_right _ _))
      (by simpa only [hx] using hZ θ) (hZd θ i) hZl
      (fun k => by simpa only [hx] using (hasDerivAt_pi.mp hWl k))
      (fun a b => by simpa only [hx] using (hasDerivAt_pi.mp (hasDerivAt_pi.mp hMl a) b))
      hVl (by simpa only [hx] using hWval θ) (hWder θ i) (by simpa only [hx] using hMval θ)
      (hMder θ i) (by simpa only [hx] using hV θ) (hVder θ i)
    refine ⟨by simpa only [hx] using hValue, ?_⟩
    rw [(hDer i 0 θ).unique hd]
    exact hPrice
  exact carrierMeanReadout_value_and_gradient_of_density x hU F D hF.continuous hD hMean hDer
    hμ hB hW (fun θ => (hRows θ 0).1) (fun i θ => (hRows θ i).2)

end QG.Scalar.Geometry.AuxiliaryPrice
