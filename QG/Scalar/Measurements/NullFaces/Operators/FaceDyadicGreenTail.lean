import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTail
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenMomentumCut

/-! Nuclearity for the continuously weighted momentum cut supplies the small
projected Green norm for the actual dyadic weight. -/

noncomputable section

open Filter MeasureTheory Set Submodule
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private abbrev K := ↥(faceOneBodyBand (Set.univ : Set Space3))

attribute [local instance] InnerProductSpace.complexToReal

/-- A nuclear expansion of the localized continuous weight makes the
squared dyadic columns arbitrarily small over the unused momentum-space
complement. The bound is on all columns of the real input space. -/
theorem faceDyadicGreen_tail_of_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α κ : Type*} (b : HilbertBasis κ ℝ V)
    {hbar R : ℝ} (hh : 0 ≤ hbar) (hR : 0 < R)
    {S : Set Space3} (hS : MeasurableSet S)
    (x C : V → K) (T : V →L[ℝ] K)
    (hC : ∀ v, frameRep (C v : RealFrameAmbient) =ᵐ[volume]
      weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹) (frameRep (x v : RealFrameAmbient)))
    (hT : ∀ v, frameRep (T v : RealFrameAmbient) =ᵐ[volume]
      S.indicator (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep (x v : RealFrameAmbient))))
    (u : α → K) (v : α → V) (hu : ∀ i, ‖u i‖ = 1) (hv : Summable fun i => ‖v i‖)
    (hNuclear : HasSum (fun i => InnerProductSpace.rankOne ℝ (u i) (v i)) T)
    (X : ℕ → Submodule ℂ K) [∀ n, (X n).HasOrthogonalProjection]
    [∀ n, ((faceOneBodyMomentumSubspace S) ⊓ (X n)ᗮ).HasOrthogonalProjection]
    (hX : Monotone X) (hDense : (⨆ n, X n).topologicalClosure = faceOneBodyMomentumSubspace S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Summable (fun k => ‖((faceOneBodyMomentumSubspace S) ⊓ (X n)ᗮ).starProjection (C (b k))‖^2) ∧
        (∑' k, ‖((faceOneBodyMomentumSubspace S) ⊓ (X n)ᗮ).starProjection (C (b k))‖^2) ≤ ε^2 := by
  let Low := faceOneBodyMomentumSubspace S
  let U (n : ℕ) := Low ⊓ (X n)ᗮ
  let A (z : V) := Low.starProjection (C z)
  have hs := (faceGreen_sq_columns_of_nuclear T b u v hu hv hNuclear).1
  have hA : Summable (fun k => ‖A (b k)‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (faceDyadicGreenColumn_le hh hR hS (hC (b k)) (hT (b k))) 2) hs
  have hStrong (k : κ) : Tendsto (fun n => (U n).starProjection (A (b k))) atTop (𝓝 0) :=
    faceGreen_unusedProjection_tendsto Low X hX hDense (Low.orthogonalProjectionOnto (C (b k)))
  have hPoint (n : ℕ) (k : κ) : (U n).starProjection (A (b k)) = (U n).starProjection (C (b k)) :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (inf_le_left : U n ≤ Low)) _
  simpa only [hPoint] using faceGreen_sq_columns_tail b A U hStrong hA hε

end QG.Scalar.Laboratory
