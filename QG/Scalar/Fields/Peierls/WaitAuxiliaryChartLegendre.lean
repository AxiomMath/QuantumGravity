import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice
import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreLimit
import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreIntegral

/-! The compact Legendre comparison on the affine chart ray. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry
open QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- Apply the compact ADM comparison to the affine chart ray. The first
variation of the tested canonical density can be compared with the
geometric Legendre density pointwise in space. Only their first
parameter derivatives are needed for the integrated conclusion. -/
theorem compactAuxiliaryADMFirstVariation_of_chartRay
    (c : Constants) (y v : Amp) (a w : Auxiliary 2) (b : TestAux) (hb : compactAux b)
    (t : ℝ) (h : ℝ → ScalarModel.Four → Mat3) (N φ : ℝ → Function4)
    (V : ℝ → Axis → Function4) (R : ℝ → Space3 → Direction) (W : ℝ → Source)
    {K : Set Space3} (hK : IsCompact K) :
    let Y := fun s : ℝ => y + s • v
    let A := fun s : ℝ => a + s • w
    let L := fun s => realizeAux (A s)
    let p := fun s => Energy.potentials (L s)
    let P := fun s => tensorLegendreRate c (h s) (N s) (V s)
    let π := fun s => scalarLegendreRate (h s) (N s) (V s) (φ s)
    let z := fun s => fieldsWithMomenta c (Energy.data (Y s)) (p s)
      (fun r => P s (t,r)) (fun r => π s (t,r))
    let Q := fun s r =>
      (⟨0,Matrix.of (fun i j => d4 (fun x => P s x i j) 0 (t,r)),0,0⟩ : Direction)
    let D := fun s => compactAuxiliaryDefectDensity c (Energy.data (Y s)) (p s)
      (1 + (L s).2.1) (L s).2.2 (R s) b
    let E := fun s => compactAuxiliaryVelocityDensity c (Energy.data (Y s)) (p s)
      (1 + (L s).2.1) (L s).2.2 (R s) b
    let F := fun sr : ℝ × Space3 => D sr.1 sr.2 + E sr.1 sr.2
    let G := fun sr : ℝ × Space3 => compactAuxiliaryDefectDensity c (z sr.1) (p sr.1)
      (fun r => N sr.1 (t,r)) (fun i r => V sr.1 i (t,r)) (Q sr.1) b sr.2
    (∀ᶠ s : ℝ in 𝓝 0, SmoothEnergy (Y s) ∧ Energy.RegularPoint c (Y s) (L s) ∧
      (∀ f ∈ auxFields (L s), ∀ n : ℕ, ContDiff ℝ n f) ∧ Energy.finite c (Y s) 0 (L s) ∧
      MatSmooth 1 (fun r => (R s r).metric) ∧
      (∀ r, (R s r).metric.IsSymm) ∧ TangentToGauge (R s) ∧
      Integrable (fun r => Hamiltonian.pairing (R s r)
        ⟨(testAux b).1.1 r • (1 : Mat3), longitudinalAt (testAux b).1.2 r, 0, 0⟩) ∧
      Integrable (D s) ∧ Integrable (E s)) →
    (∀ᶠ s : ℝ in 𝓝 0, (∀ r : Space3, RegularADM (h s) (N s) (V s) (t,r)) ∧
      (fun r => h s (t,r)) = spatialMetric c (Y s) (L s) ∧
      (fun r => N s (t,r)) = 1 + (L s).2.1 ∧
      (∀ i, (fun r => V s i (t,r)) = (L s).2.2 i) ∧
      (fun r => φ s (t,r)) = (Energy.data (Y s)).phi ∧
      (∀ r : Space3, DifferentiableAt ℝ (φ s) (t,r)) ∧
      (∀ r i j, ContDiffAt ℝ 1 (fun q => P s q i j) (t,r)) ∧
      (∀ r, (W s).1 (t,r) = sliceChartMetricTangent c (coordinates 2 (Y s),A s)
        (0,includeAux 2 b) r) ∧ (∀ r : Space3, (W s).2 (t,r) = 0)) →
    (∀ᶠ s : ℝ in 𝓝 0, ∀ r, ContDiffAt ℝ 1 F (s,r)) →
    (∀ᶠ s : ℝ in 𝓝 0, ∀ r, ContDiffAt ℝ 1 G (s,r)) →
    (∀ s r, r ∉ K → F (s,r) = 0) →
    (∀ s r, r ∉ K → G (s,r) = 0) →
    (∀ r, ∃ d, HasDerivAt (fun s => F (s,r)) d 0 ∧ HasDerivAt (fun s => G (s,r)) d 0) →
    CompactAuxiliaryADMFirstVariation c y v a w b (fun s => admMetric (h s) (N s) (V s)) φ W t := by
  intro Y A L p P π z Q D E F G hCan hGeo hF hG hFOff hGOff hMatch
  refine compactAuxiliaryADMFirstVariation_of_densities c y v a w b _ φ W t F G hK
    hF hG hFOff hGOff hMatch ?_ ?_
  · filter_upwards [hCan] with s hs
    obtain ⟨hy,hr,ha,hfinite,hm,hSymm,hGauge,hKin,hDi,hEi⟩ := hs
    let e := testAux b
    have hN : HasCompactSupport e.2.1 ∧ ∀ n : ℕ, ContDiff ℝ n e.2.1 :=
      hb _ (auxiliarySlot_mem e (true,none))
    have hV (i : Axis) : HasCompactSupport (e.2.2 i) ∧ ∀ n : ℕ, ContDiff ℝ n (e.2.2 i) :=
      hb _ (auxiliarySlot_mem e (true,some i))
    have hCI := (weakVariation_multiplier_data hr hy (fun f hf => ha f hf 1)
      (hN.2 2) hN.1 (fun i => (hV i).2 2) (fun i => (hV i).1)).1
    have hA := compactAuxiliaryActionDerivative_eq_defectDensities hy hr ha hfinite hb (R s)
      hm hSymm hGauge hKin hCI hDi hEi
    change compactAuxiliaryActionDerivative c (Y s) (L s) b = ∫ r, D s r + E s r
    rw [integral_add hDi hEi]
    exact hA
  · filter_upwards [hCan,hGeo] with s hcs hgs r
    obtain ⟨h,hh,hN,hV,hφ,hφd,hPd,hWm,hWs⟩ := hgs
    have he := sliceChartEulerPair_eq_legendreDefects c hcs.1 (A s) b h hh hN hV hφ hφd hPd r
    change _ = -G (s,r) at he
    simp only [compactEulerPairDensity, hWm r, hWs r, mul_zero, add_zero]
    exact he

end QG.Scalar.Fields
