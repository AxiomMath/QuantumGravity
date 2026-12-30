import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialAlgebra
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialJets

/-! The four radial and trace rows on a reconstructed harmonic. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Fields QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular)
open QG.Scalar.Geometry.Gauge (pullMetric)
open QG.Scalar.Geometry.ADM (d4_comm_at)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private base radius slopeR pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation flatRicci_chart flatRicci_directions
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private radialSliceDeriv radialSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "R" => radialSliceDeriv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem metric_radialTrace_rows (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a) :
    let D := P.realize hχ hz
    let p := facePastArealPole a.1 a.2
    let Y := flatRicci_chart D.q O
    let y := seedMasterSphereScalar H j O
    let F := seedMasterSphereVector H j O
    let V := metricScalarRicciVariation c.gamma (seedRicciArealMetric D)
      (pullMetric Y (v.metric P H j).1) (D.φ ∘ base) ((v.metric P H j).2 ∘ Y) p
    let r := a.2
    let k := D.k a
    let lamb := angular j
    let f := R D.φ a
    let A := -R v.lapse a + 2*v.lapse a/r - c.gamma*f*v.scalar a
    let B := R (seedMasterOddQ D v.shift) a/r^2 - (lamb-2)*R v.shear a
    let W := R (fun q => q.2^4*v.shift q) a
    V 1 1 = (2*R v.lapse a/r-c.gamma*f*R v.scalar a)*y p ∧
    (∀ i : Index, i = 2 ∨ i = 3 → 2*V 1 i = A*d4 y i p+B*F i p) ∧
    (V 2 2+V 3 3)/4 =
      (-2*(R v.clock a-k*v.lapse a)/k+lamb*v.lapse a +
        if j.type = .odd then 0 else lamb*(lamb-2)*v.shear a-lamb*W/(k*r^2))*y p := by
  intro D p Y y F V r k lamb f A B W
  let K (q : QuotientPoint) := -D.k q
  let E (q : QuotientPoint) := D.k q * (D.V q/q.2)
  let T (q : Four) := v.chartTime D (base q) * y q
  let L (q : Four) := v.chartLapse D (base q) * y q
  let U₂ (q : Four) := v.chartShift (base q) * F 2 q
  let U₃ (q : Four) := v.chartShift (base q) * F 3 q
  let C₀ := seedMasterSphereTensor H j O 2 2
  let S₀ := seedMasterSphereTensor H j O 2 3
  let C (q : Four) := v.chartShear (base q) * C₀ q
  let S (q : Four) := v.chartShear (base q) * S₀ q
  let ψ (q : Four) := v.scalar (base q) * y q
  let m := flatBondiVariation T L U₂ U₃ C S
  let G := seedRicciArealMetric D
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hrp : radius p = r := (pole_coords a.1 a.2).2.1
  have hp : base p ∈ D.patch := hb.symm ▸ ha
  have hvp : v.SmoothAt (base p) := hb.symm ▸ hv
  have hk : k ≠ 0 := (D.chart.2.2.2 _ ha).1.ne'
  have hr : r ≠ 0 := (D.chart.2.2.2 _ ha).2.1.ne'
  have hKne : K a ≠ 0 := neg_ne_zero.mpr hk
  obtain ⟨hK,hE,hG,_⟩ := P.seedMasterChart_background hχ hz hp
  have hKa : ContDiffAt ℝ 2 K a := hb ▸ hK
  have hEa : ContDiffAt ℝ 2 E a := hb ▸ hE
  obtain ⟨hm,he⟩ := v.metric_chart_residual P hχ hz H j O hp hvp
  have hm' : ContDiffAt ℝ 2 m p := hm
  have he' (i l : Index) : V i l = metricScalarRicciVariation c.gamma G m (D.φ ∘ base) ψ p i l :=
    he i l
  obtain ⟨hTq,hLq,hUq,hSq⟩ := v.chart_coefficients_smooth P hχ hz hp hvp
  have hy : ContDiffAt ℝ 2 y p :=
    (seedMasterSphereScalar_contDiff H j O).contDiffAt.of_le (by decide)
  obtain ⟨hF₂,hF₃⟩ := seedMasterSphereVector_contDiffAt H j O p
  obtain ⟨hC₀,hS₀⟩ := seedMasterSphereTensor_contDiffAt H j O p
  have hZeroY (i : Index) : d4 y 1 p = 0 ∧ d4 (d4 y 1) i p = 0 :=
    ⟨(seedMasterSphereScalar_baseJets H j O p (.inr rfl) i).1,
      (seedMasterSphereScalar_baseJets H j O p (.inr rfl) i).2.1⟩
  have hZeroF (k i : Index) : d4 (F k) 1 p = 0 ∧ d4 (d4 (F k) 1) i p = 0 :=
    ⟨(seedMasterSphereVector_baseJets H j O k p (.inr rfl) i).1,
      (seedMasterSphereVector_baseJets H j O k p (.inr rfl) i).2.1⟩
  have hZeroS (k l i : Index) :
      d4 (seedMasterSphereTensor H j O k l) 1 p = 0 ∧
        d4 (d4 (seedMasterSphereTensor H j O k l) 1) i p = 0 :=
    ⟨(seedMasterSphereTensor_baseJets H j O k l p (.inr rfl) i).1,
      (seedMasterSphereTensor_baseJets H j O k l p (.inr rfl) i).2.1⟩
  have hTj := seedMasterBackRadial_separatedJets hTq hy hZeroY
  have hLj := seedMasterBackRadial_separatedJets hLq hy hZeroY
  have hU₂j := seedMasterBackRadial_separatedJets hUq hF₂ (hZeroF 2)
  have hU₃j := seedMasterBackRadial_separatedJets hUq hF₃ (hZeroF 3)
  have hCj := seedMasterBackRadial_separatedJets hSq hC₀ (hZeroS 2 2)
  have hSj := seedMasterBackRadial_separatedJets hSq hS₀ (hZeroS 2 3)
  dsimp only at hTj hLj hU₂j hU₃j hCj hSj
  rw [hb] at hTj hLj hU₂j hU₃j hCj hSj
  have hφd := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hp)).differentiableAt_one
  have hφ₁ : d4 (D.φ ∘ base) 1 p = f := by
    change d4 (fun q => D.φ (base q)) 1 p = f
    rw [seedMasterChart_base_d4 hφd,show flatRicci_directions 1 = (0,1) from rfl,
      ← radialSliceDeriv_eq hφd,hb]
  have hAngular (i : Index) (hi : i = 2 ∨ i = 3) : flatRicci_directions i = 0 := by
    rcases hi with rfl | rfl <;> rfl
  have hφA (i : Index) (hi : i = 2 ∨ i = 3) : d4 (D.φ ∘ base) i p = 0 := by
    change d4 (fun q => D.φ (base q)) i p = 0
    rw [seedMasterChart_base_d4 hφd,hAngular i hi,map_zero]
  have hψj := seedMasterBackRadial_separatedJets (hvp.2.1.of_le (by decide)) hy hZeroY
  dsimp only at hψj
  rw [hb] at hψj
  have hψ₁ : d4 ψ 1 p = R v.scalar a*y p := hψj.1
  have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    seedMasterChart_base_contDiff.continuous.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)
  have hRatio : (fun q => L q / K (base q)) =ᶠ[𝓝 p] fun q => v.lapse (base q)*y q :=
    hNear.mono fun q hq => by
      dsimp only [L,K,chartLapse]
      field_simp [(D.chart.2.2.2 _ hq).1.ne']
  have hRatio₁ : d4 (fun q => L q/K (base q)) 1 p = R v.lapse a*y p := by
    have hd := congrArg (fun l : Four →L[ℝ] ℝ => l (unit4 1)) hRatio.fderiv_eq
    change d4 (fun q => L q/K (base q)) 1 p = d4 (fun q => v.lapse (base q)*y q) 1 p at hd
    have h := (seedMasterBackRadial_separatedJets (hvp.2.2.2.1.of_le (by decide)) hy hZeroY).1
    exact hd.trans (hb ▸ h)
  have hLsm : ContDiffAt ℝ 2 L p := by
    have hBase : ContDiffAt ℝ 2 base p := seedMasterChart_base_contDiff.contDiffAt.of_le (by decide)
    exact (hLq.comp p hBase).mul hy
  have hB₁ := seedRicci_radialVariation_of_chart T L U₂ U₃ C S hK hE hLsm
    (hb.symm ▸ hKne) (hrp.symm ▸ hr) hG hm'
  change ricciVariation G m p 1 1 = 2*d4 (fun q => L q/K (base q)) 1 p/radius p at hB₁
  obtain ⟨hlAlg,huAlg,hsAlg,huTrace,htAlg⟩ := v.chart_radial_algebra P hχ hz ha hv
  have hKjet : slopeR K p = R K a := by
    change fderiv ℝ K (base p) (0,1) = _
    rw [hb,← radialSliceDeriv_eq (hKa.differentiableAt two_ne_zero)]
  have hEjet : slopeR E p = R E a := by
    change fderiv ℝ E (base p) (0,1) = _
    rw [hb,← radialSliceDeriv_eq (hEa.differentiableAt two_ne_zero)]
  have hMix := seedRicci_mixedVariation_of_chart T L U₂ U₃ C S a.1 a.2 hr hKne hKa hEa hm'
  have hTrace := seedRicci_angularTraceVariation_of_chart T L U₂ U₃ C S a.1 a.2 hr hKne hKa hEa hm'
  obtain ⟨hDiv₂,hDiv₃⟩ := seedMasterSphere_tensor_div_atPole H j O a.1 a.2
  dsimp only at hMix hTrace hDiv₂ hDiv₃
  have hDiv₂' : d4 C₀ 2 p + d4 S₀ 3 p = -4*(lamb-2)*F 2 p := hDiv₂
  have hDiv₃' : d4 S₀ 2 p - d4 C₀ 3 p = -4*(lamb-2)*F 3 p := hDiv₃
  have hTraceU : d4 (U₂) 2 p+d4 (U₃) 3 p =
      v.chartShift a*(d4 (F 2) 2 p+d4 (F 3) 3 p) := by
    rw [(hU₂j.2.2 2 (.inl rfl)).1,(hU₃j.2.2 3 (.inr rfl)).1]
    ring
  have hTraceUr : d4 (d4 U₂ 1) 2 p+d4 (d4 U₃ 1) 3 p =
      R v.chartShift a*(d4 (F 2) 2 p+d4 (F 3) 3 p) := by
    rw [(hU₂j.2.2 2 (.inl rfl)).2.1,(hU₃j.2.2 3 (.inr rfl)).2.1]
    ring
  have hTraceL : d4 (d4 L 2) 2 p+d4 (d4 L 3) 3 p =
      v.chartLapse D a*(-4*lamb*y p) := by
    rw [(hLj.2.2 2 (.inl rfl)).2.2 2 (.inl rfl),
      (hLj.2.2 3 (.inr rfl)).2.2 3 (.inr rfl),← mul_add]
    exact congrArg ((v.chartLapse D a) * ·) (seedMasterSphere_laplacian_atPole H j O a.1 a.2)
  have hSameS : d4 (d4 S₀ 2) 3 p = d4 (d4 S₀ 3) 2 p := d4_comm_at hS₀ 2 3
  have hTraceS : d4 (d4 C 2) 2 p-d4 (d4 C 3) 3 p+2*d4 (d4 S 2) 3 p =
      v.chartShear a*(if j.type = .odd then 0 else 16*lamb*(lamb-2)*y p) := by
    rw [(hCj.2.2 2 (.inl rfl)).2.2 2 (.inl rfl),
      (hCj.2.2 3 (.inr rfl)).2.2 3 (.inr rfl),(hSj.2.2 3 (.inr rfl)).2.2 2 (.inl rfl),hSameS]
    rw [← mul_sub,show (2 : ℝ) * (v.chartShear a * d4 (d4 S₀ 3) 2 p) =
      v.chartShear a * (2 * d4 (d4 S₀ 3) 2 p) by ring,← mul_add]
    exact congrArg ((v.chartShear a) * ·)
      (seedMasterSphere_tensor_doubleDiv_atPole H j O a.1 a.2)
  have hLRatio : v.chartLapse D a*y p/K a = v.lapse a*y p := by
    dsimp only [chartLapse,K]
    field_simp [show D.k a ≠ 0 from hk]
  have hkD : (P.realize hχ hz).k a ≠ 0 := hk
  have hrD : a.2 ≠ 0 := hr
  have hLRatioR : R (v.chartLapse D) a*y p/K a -
      v.chartLapse D a*y p*R K a/(K a)^2 = R v.lapse a*y p := by
    linear_combination (norm := (dsimp only [chartLapse,K,k,r,D]; field_simp [hkD,hrD]; ring))
      -(y p)*hlAlg
  refine ⟨?_,?_,?_⟩
  · rw [he',metricScalarRicciVariation,hB₁,hRatio₁,hrp,hφ₁,hψ₁]
    ring
  · intro i hi
    rcases hi with rfl | rfl
    · rw [he',metricScalarRicciVariation,hφA 2 (.inl rfl),hφ₁,(hψj.2.2 2 (.inl rfl)).1]
      have hRaw := hMix.1
      change 2*ricciVariation G m p 1 2 = _ at hRaw
      rw [mul_sub,hRaw]
      rw [(hLj.2.2 2 (.inl rfl)).1,(hLj.2.2 2 (.inl rfl)).2.1,hU₂j.1,hU₂j.2.1,
        (hCj.2.2 2 (.inl rfl)).1,(hCj.2.2 2 (.inl rfl)).2.1,
        (hSj.2.2 3 (.inr rfl)).1,(hSj.2.2 3 (.inr rfl)).2.1,hKjet]
      dsimp only [L,U₂]
      rw [hb]
      linear_combination (norm := (dsimp only [K,k,r,A,B,D,p,F,C₀,S₀,Prod.mk.eta]; field_simp [hrD,hkD]; ring))
        (d4 y 2 p)*hlAlg + F 2 p*huAlg -
        (F 2 p)*(lamb-2)/r^2*hsAlg +
        (R v.chartShear a-2*v.chartShear a/r)/(4*r^2)*hDiv₂'
    · rw [he',metricScalarRicciVariation,hφA 3 (.inr rfl),hφ₁,(hψj.2.2 3 (.inr rfl)).1]
      have hRaw := hMix.2
      change 2*ricciVariation G m p 1 3 = _ at hRaw
      rw [mul_sub,hRaw]
      rw [(hLj.2.2 3 (.inr rfl)).1,(hLj.2.2 3 (.inr rfl)).2.1,hU₃j.1,hU₃j.2.1,
        (hSj.2.2 2 (.inl rfl)).1,(hSj.2.2 2 (.inl rfl)).2.1,
        (hCj.2.2 3 (.inr rfl)).1,(hCj.2.2 3 (.inr rfl)).2.1,hKjet]
      dsimp only [L,U₃]
      rw [hb]
      linear_combination (norm := (dsimp only [K,k,r,A,B,D,p,F,C₀,S₀,Prod.mk.eta]; field_simp [hrD,hkD]; ring))
        (d4 y 3 p)*hlAlg + F 3 p*huAlg -
        (F 3 p)*(lamb-2)/r^2*hsAlg +
        (R v.chartShear a-2*v.chartShear a/r)/(4*r^2)*hDiv₃'
  · rw [he',he',metricScalarRicciVariation,metricScalarRicciVariation,
      hφA 2 (.inl rfl),hφA 3 (.inr rfl)]
    simp only [mul_zero,zero_mul,add_zero,sub_zero]
    change (ricciVariation G m p 2 2+ricciVariation G m p 3 3)/4 = _ at hTrace
    rw [hTrace,hTraceL,hTraceS,hTraceU,hTraceUr,hTj.1,hLj.1,hKjet,hEjet]
    have hDivF : d4 (F 2) 2 p+d4 (F 3) 3 p = if j.type = .odd then 0 else -4*lamb*y p :=
      seedMasterSphere_vector_div_atPole H j O a.1 a.2
    rw [hDivF]
    dsimp only [T,L]
    rw [hb,hLRatioR,hLRatio]
    split_ifs with hj
    · linear_combination (norm := (dsimp only [K,k,r,E,D,p,chartLapse,chartShear,Prod.mk.eta]; field_simp [hrD,hkD]; ring))
        -2*y p/k*htAlg
    · linear_combination (norm := (dsimp only [K,k,r,E,D,p,W,chartLapse,chartShear,Prod.mk.eta]; field_simp [hrD,hkD]; ring))
        -2*y p/k*htAlg + lamb*y p/k*huTrace

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
