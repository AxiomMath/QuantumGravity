import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSpeedJets
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointQuotient

/-! Joint smooth radial factors of the background coefficients and scalar reads. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedFibreDerivative_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointQuotient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- One set of signed smooth factors represents the coefficients along every
physical radial line whose positive-radius reads agree with the joint chart. -/
theorem stationJointSpeed {O : Set (Param × ℝ)} {I : Set ℝ} (ho : IsOpen O) (hi : IsOpen I)
    (hc : Convex ℝ I) (h₀ : (0:ℝ) ∈ I)
    {k F U : (Param × ℝ) × ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (O ×ˢ I))
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ I)) (hU : ContDiffOn ℝ ∞ U (O ×ˢ I)) :
    ∃ k₂ d₂ f₁ : (Param × ℝ) × ℝ → ℝ,
      ContDiffOn ℝ ∞ k₂ (O ×ˢ I) ∧ ContDiffOn ℝ ∞ d₂ (O ×ˢ I) ∧
      ContDiffOn ℝ ∞ f₁ (O ×ˢ I) ∧
      ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
        {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
        (P : SeedDiamondRawInputs e z τ b) (_hχ : Completion χ) (_hz : Seed c χ θ z)
        {u : ℝ}, u ∈ P.U → ∀ p ∈ O,
        (∀ r ∈ I ∩ P.S, 0 < r →
          P.fields.k (u,r) = k (p,r) ∧ radialSliceDeriv P.fields.φ (u,r) = F (p,r) ∧
          angularSliceDeriv P.fields.φ (u,r) = U (p,r)) →
        ∀ r ∈ I ∩ P.S, 0 < r →
          P.fields.k (u,r) = 1 + r^2 * k₂ (p,r) ∧
          P.fields.V (u,r) = r + r^3 * d₂ (p,r) ∧
          F (p,r) - U (p,r) = r * f₁ (p,r) := by
  let factor (f : (Param × ℝ) × ℝ → ℝ) := seedFibreMean (seedFibreDerivative f)
  let K (a : (Param × ℝ) × ℝ) := k a - 1
  let G (a : (Param × ℝ) × ℝ) := F a - U a
  let k₂ := factor (factor K)
  let f₁ := factor G
  have hFactor {f : (Param × ℝ) × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I)) :
      ContDiffOn ℝ ∞ (factor f) (O ×ˢ I) :=
    seedFibreMean_smooth ho hi hc h₀ (seedFibreDerivative_smooth ho hi hf)
  have hK : ContDiffOn ℝ ∞ K (O ×ˢ I) := hk.sub contDiffOn_const
  have hG : ContDiffOn ℝ ∞ G (O ×ˢ I) := hF.sub hU
  have hK₂ : ContDiffOn ℝ ∞ k₂ (O ×ˢ I) := hFactor (hFactor hK)
  let scale (a : ((Param × ℝ) × ℝ) × ℝ) := (a.1.1, a.2 * a.1.2)
  let weight (a : ((Param × ℝ) × ℝ) × ℝ) := a.2^2 * k₂ (scale a)
  let d₂ (a : (Param × ℝ) × ℝ) := ∫ t in (0 : ℝ)..1, weight (a,t)
  have hD₂ : ContDiffOn ℝ ∞ d₂ (O ×ˢ I) := by
    have hScale : ContDiff ℝ ∞ scale := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
    apply contDiffOn_infty.mpr
    intro n
    refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (n := n) (ho.prod hi)
      ((ho.prod hi).preimage hScale.continuous) (f := weight) ?_
      ((contDiffOn_snd.pow 2).mul ((hK₂.of_le (by simp)).comp
        (hScale.of_le (by simp)).contDiffOn (mapsTo_preimage scale (O ×ˢ I))))
    intro a ha
    refine ⟨ha.1.1, ?_⟩
    simpa [scale, smul_eq_mul] using hc h₀ ha.1.2 (sub_nonneg.mpr ha.2.2)
      ha.2.1 (sub_add_cancel 1 a.2)
  refine ⟨k₂, d₂, f₁, hK₂, hD₂, hFactor hG, ?_⟩
  intro c x e z τ b χ θ P hχ hz u hu p hp hRead r hr hrPos
  let κ (s : ℝ) := P.fields.k (u,s)
  have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl, P.rim_pos.le⟩
  have hRight : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I ∩ P.S ∧ 0 < s := by
    have hInside : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I ∩ P.S :=
      nhdsWithin_le_nhds ((hi.inter P.open_s).mem_nhds ⟨h₀, hS₀⟩)
    exact hInside.and self_mem_nhdsWithin
  have hLimit {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
      (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) : f 0 = g 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.tendsto.mono_left nhdsWithin_le_nhds) he
  have hSeedLine : ContDiff ℝ ∞ (fun s : ℝ => (u,s)) := contDiff_const.prodMk contDiff_id
  have hChartLine : ContDiff ℝ ∞ (fun s : ℝ => (p,s)) := contDiff_const.prodMk contDiff_id
  have hSeedAt {f : QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (P.U ×ˢ P.S)) :
      ContDiffAt ℝ ∞ (fun s => f (u,s)) 0 :=
    (hf.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ⟨hu, hS₀⟩)).comp 0 hSeedLine.contDiffAt
  have hChartAt {f : (Param × ℝ) × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I)) :
      ContDiffAt ℝ ∞ (fun s => f (p,s)) 0 :=
    (hf.contDiffAt ((ho.prod hi).mem_nhds ⟨hp, h₀⟩)).comp 0 hChartLine.contDiffAt
  have hκ : ContDiffAt ℝ ∞ κ 0 := hSeedAt P.fields.smooth.1
  have hCutK := hChartAt hk
  obtain ⟨hVertexK, hVertexV⟩ := (P.fields.vertex u hu).2.2.2
  obtain ⟨hVertexFU, hVertexK', _⟩ := P.vertexScalarJet hχ hz hu
  have hK₀ : k (p,0) = 1 :=
    (hLimit hκ.continuousAt hCutK.continuousAt
      (hRight.mono fun s hs => (hRead s hs.1 hs.2).1)).symm.trans hVertexK
  have hK₁ : seedFibreDerivative K (p,0) = 0 := by
    have hDeriv : deriv κ =ᶠ[𝓝[>] (0 : ℝ)] deriv (fun s => k (p,s)) := by
      filter_upwards [hRight] with s hs
      have hEq : κ =ᶠ[𝓝 s] fun t => k (p,t) :=
        (((hi.inter P.open_s).inter isOpen_Ioi).eventually_mem
          (show s ∈ (I ∩ P.S) ∩ Ioi 0 from ⟨hs.1, hs.2⟩)).mono
          fun t ht => (hRead t ht.1 ht.2).1
      exact hEq.deriv_eq
    have hAtZero := hLimit (hκ.derivWithin (m := 1) (by simp)).continuousAt
      (hCutK.derivWithin (m := 1) (by simp)).continuousAt hDeriv
    have hK' : seedFibreDerivative k (p,0) = 0 :=
      (seedFibreDerivative_eq ho hi hk hp h₀).deriv.symm.trans (hAtZero.symm.trans hVertexK')
    exact (seedFibreDerivative_eq ho hi hK hp h₀).unique
      (((seedFibreDerivative_eq ho hi hk hp h₀).sub_const 1).congr_deriv hK')
  have hKFactor₀ : factor K (p,0) = 0 := by
    simp [factor, seedFibreMean, hK₁]
  have hKRead (s : ℝ) (hs : s ∈ I) : k (p,s) = 1 + s^2 * k₂ (p,s) := by
    have hFirst : K (p,s) = K (p,0) + s * factor K (p,s) :=
      seedFibreTaylor_one ho hi hc h₀ hK hp hs
    have hSecond : factor K (p,s) = factor K (p,0) + s * k₂ (p,s) :=
      seedFibreTaylor_one ho hi hc h₀ (hFactor hK) hp hs
    rw [hSecond, hKFactor₀, show K (p,0) = 0 from sub_eq_zero.mpr hK₀] at hFirst
    dsimp only [K] at hFirst
    linear_combination hFirst
  obtain ⟨hφu, hφr⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hF₀ : radialSliceDeriv P.fields.φ (u,0) = F (p,0) :=
    hLimit (hSeedAt hφr).continuousAt (hChartAt hF).continuousAt
      (hRight.mono fun s hs => (hRead s hs.1 hs.2).2.1)
  have hU₀ : angularSliceDeriv P.fields.φ (u,0) = U (p,0) :=
    hLimit (hSeedAt hφu).continuousAt (hChartAt hU).continuousAt
      (hRight.mono fun s hs => (hRead s hs.1 hs.2).2.2)
  have hG₀ : G (p,0) = 0 := sub_eq_zero.mpr (hF₀.symm.trans (hVertexFU.trans hU₀))
  have hGRead : G (p,r) = r * f₁ (p,r) := by
    have hTaylor : G (p,r) = G (p,0) + r * f₁ (p,r) :=
      seedFibreTaylor_one ho hi hc h₀ hG hp hr.1
    rwa [hG₀, zero_add] at hTaylor
  refine ⟨(hRead r hr hrPos).1.trans (hKRead r hr.1), ?_, hGRead⟩
  let v (s : ℝ) := P.fields.V (u,s) - s
  let g (a : (Param × ℝ) × ℝ) := a.2^2 * k₂ a
  have hSubI := hc.ordConnected.out h₀ hr.1
  have hSubS := P.convex_s.ordConnected.out hS₀ hr.2
  have hVCont : ContinuousOn v (Icc 0 r) :=
    (P.fields.smooth.2.1.continuousOn.comp hSeedLine.continuous.continuousOn
      (fun _ hs => ⟨hu, hSubS hs⟩)).sub continuous_id.continuousOn
  have hIntCont : ContinuousOn (fun s => g (p,s)) (Icc 0 r) :=
    (((contDiffOn_snd.pow 2).mul hK₂).continuousOn.comp
      hChartLine.continuous.continuousOn (fun _ hs => ⟨hp, hSubI hs⟩))
  have hVD (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt v (g (p,s)) s := by
    have hs₁ := Ioo_subset_Icc_self hs
    have hKS := (hRead s ⟨hSubI hs₁, hSubS hs₁⟩ hs.1).1.trans (hKRead s (hSubI hs₁))
    refine ((P.fields.radialEinstein (u,s) ⟨hu, hSubS hs₁⟩ hs.1).fun_sub
      (hasDerivAt_id' s)).congr_deriv ?_
    rw [hKS]
    change 1 + s^2 * k₂ (p,s) - 1 = s^2 * k₂ (p,s)
    ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrPos.le hVCont hVD
    (hIntCont.intervalIntegrable_of_Icc hrPos.le)
  have hMean : seedFibreMean g (p,r) = r^2 * d₂ (p,r) := by
    change (∫ t in (0 : ℝ)..1, (t*r)^2 * k₂ (p,t*r)) =
      r^2 * ∫ t in (0 : ℝ)..1, t^2 * k₂ (p,t*r)
    simp_rw [show ∀ t : ℝ, (t*r)^2 * k₂ (p,t*r) = r^2 * (t^2 * k₂ (p,t*r)) by
      intro t
      ring]
    rw [intervalIntegral.integral_const_mul]
  rw [← seedFibreMean_mul_eq_integral g p r, hMean,
    show v 0 = 0 by simp [v, hVertexV], sub_zero] at hInt
  dsimp only [v] at hInt
  linear_combination -hInt

end QG.Scalar.Measurements.Stations
