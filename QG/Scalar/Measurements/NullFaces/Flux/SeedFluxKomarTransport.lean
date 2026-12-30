import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarTransportDensity

/-! Local covariance of the Einstein–scalar Komar cut. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Scalar.Geometry.Gauge QG.Scalar.Fields
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private admBump_exists admBump_smul from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private symmetric_bumpExtension boundaryFlux_direction_germ
  from QG.Scalar.Integration.Charts.CurrentCovariance
open private reciprocity_matrixD_germ einsteinScalarBoundaryFlux_background_germ
  from QG.Scalar.Fields.Slices.WaitSourceReciprocity
open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem komarDensity_metric_germ {c : Constants} {g k : Metric4}
    {X : Four → Four} {p : Four} (hg : g =ᶠ[𝓝 p] k) (a b : Index) :
    faceKomarDensity c g X a b p = faceKomarDensity c k X a b p := by
  simp only [faceKomarDensity, densityInv, faceVectorDerivative, connection_eq_sum,
    connectionNumerator, reciprocity_matrixD_germ hg, hg.eq_of_nhds]

private theorem komarCut_metric_germ {c : Constants} {g k : Metric4} {φ ψ : Function4}
    {u v : Source} {X : Four → Four} {p : Four} (hg : g =ᶠ[𝓝 p] k)
    (hφ : φ =ᶠ[𝓝 p] ψ) (hm : u.1 =ᶠ[𝓝 p] v.1) (hψ : u.2 =ᶠ[𝓝 p] v.2) :
    Matrix.of (fun a b => faceKomarCutDensity c g φ u X a b p) =
      Matrix.of (fun a b => faceKomarCutDensity c k ψ v X a b p) := by
  have hV (a b : Index) : faceKomarVariation c g u.1 X a b p =
      faceKomarVariation c k v.1 X a b p := by
    unfold faceKomarVariation
    congr 1
    funext t
    apply komarDensity_metric_germ
    filter_upwards [hg, hm] with q hq hmq
    simp only [affineMetric, hq, hmq]
  have hF (a : Index) : einsteinScalarBoundaryFlux c g φ u a p =
      einsteinScalarBoundaryFlux c k ψ v a p :=
    (einsteinScalarBoundaryFlux_background_germ hg hφ a).trans
      (boundaryFlux_direction_germ hm hψ a)
  ext a b
  simp only [Matrix.of_apply,faceKomarCutDensity,hV,hF]

/-- On open chart domains the cut has two contravariant indices and
density weight one. The relation between the displacement fields is a germ. -/
theorem faceKomarCutDensity_pullMetric_on_abs (c : Constants) {f X Z : Four → Four}
    {g : Metric4} {φ : Function4} {v : Source} {O S : Set Four} {p : Four}
    (hO : IsOpen O) (hS : IsOpen S) (hp : p ∈ O) (hx : f p ∈ S)
    (hf : ContDiffOn ℝ 2 f O)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (_hvs : ContDiffOn ℝ ∞ v.2 S)
    (hGsym : ∀ q ∈ S, (g q).IsSymm) (hVsym : ∀ q ∈ S, (v.1 q).IsSymm)
    (hX : ContDiffAt ℝ 1 X (f p)) (hZ : ContDiffAt ℝ 1 Z p)
    (hLink : (fun q => fderiv ℝ f q (Z q)) =ᶠ[𝓝 p] X ∘ f)
    (hJ : (jacobian f p).det ≠ 0) (hG : (g (f p)).det < 0) :
    let J := jacobian f p
    let K := Matrix.of (fun a b => faceKomarCutDensity c g φ v X a b (f p))
    Matrix.of (fun a b => faceKomarCutDensity c (pullMetric f g) (φ ∘ f)
      (pullMetric f v.1,v.2 ∘ f) Z a b p) = |J.det| • (J⁻¹ * K * J⁻¹ᵀ) := by
  obtain ⟨b, hb⟩ := admBump_exists hO hp
  obtain ⟨d, hd⟩ := admBump_exists hS hx
  let F : Four → Four := fun q => b q • f q
  let G : Metric4 := fun q => d q • g q
  let Φ : Function4 := fun q => d q • φ q
  let V : Source := (fun q => d q • v.1 q, fun q => d q • v.2 q)
  have hFC : ContDiff ℝ 2 F := admBump_smul hO hf b hb
  have hGC : SmoothMatrix 1 G := fun i j => admBump_smul hS ((hg i j).of_le (by simp)) d hd
  have hVC : SmoothMatrix 1 V.1 := fun i j => admBump_smul hS ((hv i j).of_le (by simp)) d hd
  have hΦC : ContDiff ℝ 1 Φ := admBump_smul hS (hφ.of_le (by simp)) d hd
  have hSymG : ∀ q, (G q)ᵀ = G q := symmetric_bumpExtension d hd fun q hq => (hGsym q hq).eq
  have hSymV : ∀ q, (V.1 q)ᵀ = V.1 q := symmetric_bumpExtension d hd fun q hq => (hVsym q hq).eq
  have hFe : F =ᶠ[𝓝 p] f := b.eventuallyEq_one.mono fun q hq => by simp [F,hq]
  have hDf : fderiv ℝ F =ᶠ[𝓝 p] fderiv ℝ f := hFe.fderiv
  have hJg : jacobian F =ᶠ[𝓝 p] jacobian f := hDf.fun_comp matrixOf
  have hF₀ : F p = f p := hFe.eq_of_nhds
  have hFx : Tendsto F (𝓝 p) (𝓝 (f p)) := hF₀ ▸ hFC.continuous.continuousAt
  have he {E : Type} [MulAction ℝ E] (w : Four → E) :
      (fun q => d q • w q) =ᶠ[𝓝 (f p)] w := d.eventuallyEq_one.mono fun q hq => by
        change (d q : ℝ) = 1 at hq
        simp only [hq,one_smul]
  have hComp {E : Type} {A B : Four → E} (hAB : A =ᶠ[𝓝 (f p)] B) :
      A ∘ F =ᶠ[𝓝 p] B ∘ f := (hAB.comp_tendsto hFx).trans (hFe.fun_comp B)
  have hPull {A B : Metric4} (hAB : A =ᶠ[𝓝 (f p)] B) :
      pullMetric F A =ᶠ[𝓝 p] pullMetric f B := by
    filter_upwards [hJg,hComp hAB] with q hD hA
    change A (F q) = B (f q) at hA
    simp only [pullMetric,hD,hA]
  have hGe : G =ᶠ[𝓝 (f p)] g := he g
  have hDet : (G (F p)).det < 0 := by rwa [hF₀,hGe.eq_of_nhds]
  have hLinkF : (fun q => fderiv ℝ F q (Z q)) =ᶠ[𝓝 p] X ∘ F := by
    filter_upwards [hFe,hDf,hLink] with q hq hD hL
    change fderiv ℝ F q (Z q) = X (F q)
    rw [hD,hq]
    exact hL
  have h := faceKomarCutDensity_pullMetric_abs c hFC hGC hVC hΦC hSymG hSymV
    (hF₀ ▸ hX.differentiableAt one_ne_zero) (hZ.differentiableAt one_ne_zero)
    hLinkF (hJg.eq_of_nhds ▸ hJ) hDet
  dsimp only at h ⊢
  rw [hJg.eq_of_nhds,hF₀,komarCut_metric_germ hGe (he φ) (he v.1) (he v.2)] at h
  exact (komarCut_metric_germ (hPull hGe) (hComp (he φ)) (hPull (he v.1))
    (hComp (he v.2))).symm.trans h

end QG.Scalar.Laboratory
