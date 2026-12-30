import QG.Scalar.Fields.Slices.ReducedWaveADMLower
import QG.Scalar.Geometry.Spacetime.FrameCurvature
import QG.Scalar.Geometry.Spacetime.ScalarDivergence

/-! The ten independent covariant metric components and the scalar component. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (connection_local contDiffAt_metric_iff ricci_symmetric_local)
open QG.Scalar.Geometry.Gauge (matrixD gamma)

/-- The independent metric components, with the first index at most the second. -/
abbrev SymmetricMetricSlot := {ij : Index × Index // ij.1 ≤ ij.2}

/-- The scalar component and ten independent metric components. -/
abbrev ReducedEinsteinScalarSlot := Option SymmetricMetricSlot

/-- The stored component representing either ordering of the two metric indices. -/
def symmetricMetricSlot (i j : Index) : SymmetricMetricSlot :=
  ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

theorem symmetricMetricSlot_swap (i j : Index) : symmetricMetricSlot i j = symmetricMetricSlot j i := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (max_comm _ _)

@[simp] theorem symmetricMetricSlot_ordered (ij : SymmetricMetricSlot) :
    symmetricMetricSlot ij.1.1 ij.1.2 = ij := by
  apply Subtype.ext
  exact Prod.ext (min_eq_left ij.2) (max_eq_right ij.2)

def reducedSymmetricMetricReadout (i j : Index) : (ReducedEinsteinScalarSlot → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (some (symmetricMetricSlot i j))

def reducedScalarReadout : (ReducedEinsteinScalarSlot → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none

def reducedEinsteinScalarLabel (i : ReducedEinsteinScalarSlot) : Option (Index × Index) :=
  i.map Subtype.val

def reducedSymmetricMetric (u : ReducedEinsteinScalarSlot → Function4) (p : Four) : Tensor :=
  Matrix.of fun i j => u (some (symmetricMetricSlot i j)) p

theorem reducedSymmetricMetric_symm (u : ReducedEinsteinScalarSlot → Function4) (p : Four) :
    (reducedSymmetricMetric u p).IsSymm := by
  ext i j
  change u (some (symmetricMetricSlot j i)) p = u (some (symmetricMetricSlot i j)) p
  rw [symmetricMetricSlot_swap]

/-- The Ricci–scalar first variation is symmetric on locally symmetric input
metrics, using the derivative of the actual Ricci tensor along the affine ray. -/
theorem metricScalarRicciVariation_symm {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p)
    (hm : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hdet : IsUnit (g p).det) (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p)
    (γ : ℝ) (i j : Index) :
    metricScalarRicciVariation γ g m φ ψ p i j = metricScalarRicciVariation γ g m φ ψ p j i := by
  let G := affineMetric g m
  let Φ := affineScalar φ ψ
  have hdetNear : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (G t p).det := by
    have hc : Continuous (fun t : ℝ => G t p) := continuous_const.add (continuous_id.smul continuous_const)
    have hd₀ : (G 0 p).det ≠ 0 := by simpa only [G, affineMetric_zero] using hdet.ne_zero
    have h := (hc.matrix_det.continuousAt (x := 0)).eventually_ne hd₀
    exact h.mono fun _ ht => isUnit_iff_ne_zero.mpr ht
  have hGreg (t : ℝ) : ContDiffAt ℝ 2 (G t) p :=
    contDiffAt_metric_iff.mpr fun a b => (hg a b).add (contDiffAt_const.mul (hm a b))
  have hGsymm (t : ℝ) : ∀ᶠ q in 𝓝 p, (G t q).IsSymm := by
    filter_upwards [hgs,hms] with q hqg hqm
    exact hqg.add (hqm.smul t)
  have hR : ∀ᶠ t : ℝ in 𝓝 0, (ricci (G t) p).IsSymm := by
    filter_upwards [hdetNear] with t ht
    have hdu : ∀ᶠ q in 𝓝 p, IsUnit (G t q).det := by
      have h := (continuous_id.matrix_det.continuousAt.comp (hGreg t).continuousAt).eventually_ne ht.ne_zero
      exact h.mono fun _ hz => isUnit_iff_ne_zero.mpr hz
    have hconn : ∀ᶠ q in 𝓝 p,
        (∀ k, matrixD (G t) k q = (gamma (G t) k q)ᵀ * G t q + G t q * gamma (G t) k q) ∧
          ∀ k l a, gamma (G t) k q a l = gamma (G t) l q a k := by
      filter_upwards [(hGsymm t).eventually_nhds,hdu] with q hq hqu
      exact connection_local hq hqu
    exact ricci_symmetric_local (hGreg t) ht (fun k => hconn.mono fun q hq => hq.1 k)
      (fun k l a => hconn.mono fun q hq => hq.2 k l a)
  have he : (fun t => ricci (G t) p i j - γ / 2 * (d4 (Φ t) i p * d4 (Φ t) j p)) =ᶠ[𝓝 0]
      fun t => ricci (G t) p j i - γ / 2 * (d4 (Φ t) j p * d4 (Φ t) i p) := by
    filter_upwards [hR] with t ht
    rw [ht.apply j i, mul_comm (d4 (Φ t) i p)]
  have hij := (hasDerivAt_metricScalarRicci_affine hg hm hdet hφ hψ γ i j).deriv
  have hji := (hasDerivAt_metricScalarRicci_affine hg hm hdet hφ hψ γ j i).deriv
  exact hij.symm.trans (he.deriv_eq.trans hji)

def reducedSymmetricBoxSource (J : Tensor) (F : ℝ) : ReducedEinsteinScalarSlot → ℝ
  | none => F
  | some ij => -2 * J ij.1.1 ij.1.2

/-- The eleven covariant wave equations with the ADM coupling give exactly the
reduced scalar equation and every ordered entry of the symmetric metric equation. -/
theorem reducedEinsteinScalar_components_iff {γ : ℝ} {g : Metric4} {φ : Function4} {p : Four}
    {N : Function4} {V : Four → Axis → ℝ} (hN : N p ≠ 0)
    {u : ReducedEinsteinScalarSlot → Function4} (hu : ∀ i, ContDiffAt ℝ 2 (u i) p)
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p) (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hdet : IsUnit (g p).det) (hφ : ContDiffAt ℝ 2 φ p) {J : Tensor} (hJ : J.IsSymm) (F : ℝ) :
    let m : Metric4 := reducedSymmetricMetric u
    let ψ : Function4 := u none
    let U := fun i => admScalarWaveState N V (u i) p
    (∀ i, box g (u i) p = reducedSymmetricBoxSource J F i + admReducedBoxLower γ g φ p (N p) (V p)
      reducedSymmetricMetricReadout reducedScalarReadout (reducedEinsteinScalarLabel i) U) ↔
    ((∀ i j, metricScalarRicciVariation γ g m φ ψ p i j -
        (waveGaugeCovariantDerivative γ g m φ ψ p i j + waveGaugeCovariantDerivative γ g m φ ψ p j i) / 2 = J i j) ∧
      scalarWaveVariation g m φ ψ p + ∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p = F) := by
  intro m ψ U
  have hm (a b : Index) : ContDiffAt ℝ 2 (fun q => m q a b) p := hu _
  have hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm := Eventually.of_forall (reducedSymmetricMetric_symm u)
  have hsym (i j : Index) := metricScalarRicciVariation_symm hg hm hgs hms hdet
    (hφ.differentiableAt two_ne_zero) ((hu none).differentiableAt two_ne_zero) γ i j
  have hreadM : (fun q => Matrix.of fun a b => reducedSymmetricMetricReadout a b (fun k => u k q)) = m := rfl
  have hreadψ : (fun q => reducedScalarReadout (fun k => u k q)) = ψ := rfl
  have hreadU : (fun k => admScalarWaveState N V (u k) p) = U := rfl
  have hscalar := admReducedBoxLower_scalar_iff (γ := γ) (g := g) (φ := φ) (p := p) N V u
    reducedSymmetricMetricReadout reducedScalarReadout F
  dsimp only at hscalar
  rw [hreadM, hreadψ, hreadU] at hscalar
  have hmetric (ij : SymmetricMetricSlot) := admReducedBoxLower_metric_iff (γ := γ) (V := V) (f := u) hN
    reducedSymmetricMetricReadout reducedScalarReadout hg hdet hgs hφ hu ij.1.1 ij.1.2
    (J ij.1.1 ij.1.2) hms
  have hordered (ij : SymmetricMetricSlot) :
      (box g (u (some ij)) p = reducedSymmetricBoxSource J F (some ij) + admReducedBoxLower γ g φ p
        (N p) (V p) reducedSymmetricMetricReadout reducedScalarReadout (reducedEinsteinScalarLabel (some ij)) U) ↔
      (metricScalarRicciVariation γ g m φ ψ p ij.1.1 ij.1.2 -
        (waveGaugeCovariantDerivative γ g m φ ψ p ij.1.1 ij.1.2 +
          waveGaugeCovariantDerivative γ g m φ ψ p ij.1.2 ij.1.1) / 2 = J ij.1.1 ij.1.2) := by
    have hf : (fun q => (Matrix.of fun a b => reducedSymmetricMetricReadout a b (fun k => u k q))
        ij.1.1 ij.1.2) = u (some ij) := by
      funext q
      change u (some (symmetricMetricSlot ij.1.1 ij.1.2)) q = _
      rw [symmetricMetricSlot_ordered]
    have he := hmetric ij
    dsimp only at he
    rw [hreadM, hreadψ, hf, hreadU] at he
    rcases ij with ⟨⟨a,b⟩,hab⟩
    dsimp only at he
    dsimp only [reducedSymmetricBoxSource, reducedEinsteinScalarLabel, Option.map]
    exact he.symm
  constructor
  · intro h
    refine ⟨fun i j => ?_, hscalar.mpr (h none)⟩
    rcases le_total i j with hij | hji
    · exact (hordered ⟨(i,j),hij⟩).mp (h (some ⟨(i,j),hij⟩))
    · rw [hsym i j, hJ.apply j i, add_comm]
      exact (hordered ⟨(j,i),hji⟩).mp (h (some ⟨(j,i),hji⟩))
  · rintro ⟨hJ, hF⟩ (_ | ij)
    · exact hscalar.mp hF
    · exact (hordered ij).mpr (hJ ij.1.1 ij.1.2)

end QG.Scalar.Fields
