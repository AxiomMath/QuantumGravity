import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialJets
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRicciShape
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShapeQuotient
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShapeJets

/-! The two trace-free angular Einstein rows for a reconstructed column. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (pullMetric)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private base pole_coords slopeR from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation flatRicci_chart flatRicci_directions
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private seedRicci_angularOffDiag_of_chart
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularChart
open private radialSliceDeriv angularSliceDeriv radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Both trace-free angular components vanish at every rotated pole of the
same signed, positive-radius chart. -/
theorem metric_traceFreeAngularEinstein (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool)
    (H : Harmonics) (j : ModeIndex) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a)
    (hRow : if j.type = .odd then v.OddAt (P.realize hχ hz) (angular j) a
      else v.EvenAt P positive j a) :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q O
    let p := facePastArealPole a.1 a.2
    let R := metricScalarRicciVariation c.gamma (seedRicciArealMetric D)
      (pullMetric Y (v.metric P H j).1) (D.φ ∘ base) ((v.metric P H j).2 ∘ Y) p
    R 2 3 = 0 ∧ R 2 2 = R 3 3 := by
  intro D Y p R
  let r := a.2
  let k := D.k a
  let V := D.V a
  let K (q : QuotientPoint) := -D.k q
  let E (q : QuotientPoint) := D.k q * (D.V q/q.2)
  let f := seedMasterSphereScalar H j O
  let F := seedMasterSphereVector H j O
  let B := seedMasterSphereTensor H j O
  let T (q : Four) := v.chartTime D (base q) * f q
  let L (q : Four) := v.chartLapse D (base q) * f q
  let A₁ (q : Four) := v.chartShift (base q) * F 2 q
  let A₂ (q : Four) := v.chartShift (base q) * F 3 q
  let C (q : Four) := v.chartShear (base q) * B 2 2 q
  let S (q : Four) := v.chartShear (base q) * B 2 3 q
  let M := flatBondiVariation T L A₁ A₂ C S
  let Q := ricciVariation (seedRicciArealMetric D) M p
  let d := V/r
  let dr := k/r-V/r^2
  let s := v.shear
  let Z (q : QuotientPoint) := q.2^2*v.shift q
  let W := 2*r*radialSliceDeriv (angularSliceDeriv (fun q => q.2*s q)) a -
    radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv s q) a -
    k*v.lapse a + radialSliceDeriv Z a
  have hp : base p = a := (pole_coords a.1 a.2).1
  have hpD : base p ∈ D.patch := hp.symm ▸ ha
  have hData := D.chart.2.2.2 a ha
  have hr : r ≠ 0 := hData.2.1.ne'
  have hk : k ≠ 0 := hData.1.ne'
  have hK₀ : K a ≠ 0 := neg_ne_zero.mpr hk
  have hVa := P.seedSphere_V_contDiffAt hχ hz a ha 1
  have hVr : radialSliceDeriv D.V a = k := hData.2.2.1
  obtain ⟨hK,hE,_,_⟩ := P.seedMasterChart_background hχ hz hpD
  change ContDiffAt ℝ 2 K (base p) at hK
  change ContDiffAt ℝ 2 E (base p) at hE
  rw [hp] at hK hE
  obtain ⟨hM,hRes⟩ := v.metric_chart_residual P hχ hz H j O hpD (hp.symm ▸ hv)
  change ContDiffAt ℝ 2 M p at hM
  have hdEq : (fun q => -E q/K q) =ᶠ[𝓝 a] fun q => D.V q/q.2 := by
    filter_upwards [D.chart.1.mem_nhds ha] with q hq
    have hqk := (D.chart.2.2.2 q hq).1.ne'
    dsimp only [K,E]
    field_simp [hqk]
  have hd : -E a/K a = d := hdEq.eq_of_nhds
  have hdr : -(slopeR E p/K a-E a*slopeR K p/(K a)^2) = dr := by
    have hKer := ((seedUpper_sliceR (hE.differentiableAt two_ne_zero)).neg.fun_div
      (seedUpper_sliceR (hK.differentiableAt two_ne_zero)) hK₀).deriv
    simp only [Pi.neg_apply, radialSliceDeriv_eq (hE.differentiableAt two_ne_zero),
      radialSliceDeriv_eq (hK.differentiableAt two_ne_zero)] at hKer
    have hNear := hdEq.comp_tendsto (show Tendsto (fun t : ℝ => (a.1,t)) (𝓝 a.2) (𝓝 a) from
      (continuous_const.prodMk continuous_id).continuousAt)
    calc
      _ = radialSliceDeriv (fun q => -E q/K q) a := by
        unfold slopeR
        rw [hp]
        change _ = deriv (fun t : ℝ => -E (a.1,t)/K (a.1,t)) a.2
        rw [hKer]
        field_simp [hK₀]
        ring
      _ = radialSliceDeriv (fun q => D.V q/q.2) a := hNear.deriv_eq
      _ = dr := by
        rw [P.seedMasterChart_background_ratio hχ hz ha]
        change (k-V/r)/r = k/r-V/r^2
        field_simp [hr]
  have hBG : K a+d+r*dr = 0 := by
    change -k+V/r+r*(k/r-V/r^2) = 0
    field_simp [hr]
    ring
  have hDR : dr-2*d/r = k/r-3*V/r^2 := by
    change k/r-V/r^2-2*(V/r)/r = k/r-3*V/r^2
    ring
  have hDC : 2*d/r^2-2*dr/r = 4*V/r^3-2*k/r^2 := by
    change 2*(V/r)/r^2-2*(k/r-V/r^2)/r = 4*V/r^3-2*k/r^2
    ring
  obtain ⟨_,hL₀,hA₀,hC₀⟩ := v.chart_coefficients_smooth P hχ hz ha hv
  have hL : ContDiffAt ℝ 2 (v.chartLapse D) (base p) := hp.symm ▸ hL₀
  have hA : ContDiffAt ℝ 2 v.chartShift (base p) := hp.symm ▸ hA₀
  have hC : ContDiffAt ℝ 2 v.chartShear (base p) := hp.symm ▸ hC₀
  have hFs : ContDiffAt ℝ 2 f p := (seedMasterSphereScalar_contDiff H j O).contDiffAt.of_le (by decide)
  obtain ⟨hF₂,hF₃⟩ := seedMasterSphereVector_contDiffAt H j O p
  obtain ⟨hB₂₂,hB₂₃⟩ := seedMasterSphereTensor_contDiffAt H j O p
  obtain ⟨hTime,hRad⟩ := seedMaster_backShape_quotient
    (hv.1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) hVa.differentiableAt_one hr hVr
  change 2*radialSliceDeriv (angularSliceDeriv v.chartShear) a -
    2*angularSliceDeriv v.chartShear a/r = _ at hTime
  change d*radialSliceDeriv (radialSliceDeriv v.chartShear) a +
    (k/r-3*V/r^2)*radialSliceDeriv v.chartShear a +
    (4*V/r^3-2*k/r^2)*v.chartShear a = _ at hRad
  have hFactor (i : Index) (hb : ContDiffAt ℝ 2 (B 2 i) p) :
      let X (q : Four) := v.chartShear (base q) * B 2 i q
      (2*d4 (d4 X 1) 0 p - 2*d4 X 0 p/r =
        (2*r*radialSliceDeriv (angularSliceDeriv (fun q => q.2*s q)) a) * B 2 i p) ∧
      (d*d4 (d4 X 1) 1 p + (k/r-3*V/r^2)*d4 X 1 p +
        (4*V/r^3-2*k/r^2)*X p = radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv s q) a * B 2 i p) := by
    intro X
    have hJets (l : Index) (hl : l = 0 ∨ l = 1) (m : Index) :=
      seedMasterSphereTensor_baseJets H j O 2 i p hl m
    have h0 := (seedMasterBackTime_separatedJets hC hb
      (fun m => ⟨(hJets 0 (.inl rfl) m).1,(hJets 0 (.inl rfl) m).2.1⟩)).1
    have h01 := seedMaster_backShape_timeRadialJet hC hb
      (hJets 0 (.inl rfl) 1).1 (hJets 1 (.inr rfl) 0).1 (hJets 0 (.inl rfl) 1).2.1
    obtain ⟨h1,h11,_⟩ := seedMasterBackRadial_separatedJets hC hb
      (fun m => ⟨(hJets 1 (.inr rfl) m).1,(hJets 1 (.inr rfl) m).2.1⟩)
    change d4 X 0 p = _ at h0
    rw [hp] at h0 h1 h01 h11
    have hX : X p = v.chartShear a * B 2 i p := by unfold X; rw [hp]
    constructor
    · rw [h0,h01,← hTime]
      ring
    · rw [h1,h11,hX,← hRad]
      ring
  obtain ⟨hCtime,hCrad⟩ := hFactor 2 hB₂₂
  obtain ⟨hStime,hSrad⟩ := hFactor 3 hB₂₃
  have hShift : radialSliceDeriv v.chartShift a = -radialSliceDeriv Z a := by
    change deriv (fun t => -(t^2) * v.shift (a.1,t)) r =
      -deriv (fun t => t^2*v.shift (a.1,t)) r
    simp only [neg_mul, deriv.fun_neg]
  have hShiftJet (i l : Index) (hi : i = 2 ∨ i = 3) (hF : ContDiffAt ℝ 2 (F l) p) :
      d4 (d4 (fun q => v.chartShift (base q)*F l q) 1) i p =
        -radialSliceDeriv Z a*d4 (F l) i p := by
    have hJets (m : Index) := seedMasterSphereVector_baseJets H j O l p (.inr rfl) m
    have h := ((seedMasterBackRadial_separatedJets hA hF
      (fun m => ⟨(hJets m).1,(hJets m).2.1⟩)).2.2 i hi).2.1
    change d4 (d4 (fun q => v.chartShift (base q)*F l q) 1) i p = _ at h
    rw [h,hp,hShift]
  have hShift23 : d4 (d4 A₂ 1) 2 p+d4 (d4 A₁ 1) 3 p =
      -radialSliceDeriv Z a*B 2 3 p := by
    unfold A₂ A₁
    rw [hShiftJet 2 3 (.inl rfl) hF₃,hShiftJet 3 2 (.inr rfl) hF₂]
    have h := seedMasterSphere_vector_symm_atPole H j O a.1 a.2
    change d4 (F 3) 2 p + d4 (F 2) 3 p = B 2 3 p at h
    rw [← h]
    ring
  have hShift22 : d4 (d4 A₁ 1) 2 p-d4 (d4 A₂ 1) 3 p =
      -radialSliceDeriv Z a*B 2 2 p := by
    unfold A₁ A₂
    rw [hShiftJet 2 2 (.inl rfl) hF₂,hShiftJet 3 3 (.inr rfl) hF₃]
    have h := seedMasterSphere_vector_diag_atPole H j O a.1 a.2
    change d4 (F 2) 2 p - d4 (F 3) 3 p = B 2 2 p at h
    rw [← h]
    ring
  have hLJet (i l : Index) (hi : i = 2 ∨ i = 3) (hl : l = 2 ∨ l = 3) :
      d4 (d4 L l) i p = (-k*v.lapse a)*d4 (d4 f l) i p := by
    unfold L
    have hJets (m : Index) := seedMasterSphereScalar_baseJets H j O p (.inr rfl) m
    have h := ((seedMasterBackRadial_separatedJets hL hFs
      (fun m => ⟨(hJets m).1,(hJets m).2.1⟩)).2.2 i hi).2.2 l hl
    change d4 (d4 (fun q => v.chartLapse D (base q)*f q) l) i p = _ at h
    rw [h,hp]
    rfl
  have hL23 : 2*d4 (d4 L 2) 3 p = (-k*v.lapse a)*B 2 3 p := by
    rw [hLJet 3 2 (.inr rfl) (.inl rfl)]
    by_cases hj : j.type = .odd
    · have hOdd : v.OddAt D (angular j) a := by simpa only [hj,ite_true] using hRow
      simp [hOdd.2.1]
    have h := seedMasterSphere_scalar_mixed_atPole H hj O a.1 a.2
    change d4 (d4 f 2) 3 p = B 2 3 p/2 at h
    rw [h]
    ring
  have hL22 : d4 (d4 L 2) 2 p-d4 (d4 L 3) 3 p = (-k*v.lapse a)*B 2 2 p := by
    rw [hLJet 2 2 (.inl rfl) (.inl rfl),hLJet 3 3 (.inr rfl) (.inr rfl)]
    by_cases hj : j.type = .odd
    · have hOdd : v.OddAt D (angular j) a := by simpa only [hj,ite_true] using hRow
      simp [hOdd.2.1]
    have h := seedMasterSphere_scalar_diag_atPole H hj O a.1 a.2
    change d4 (d4 f 2) 2 p - d4 (d4 f 3) 3 p = B 2 2 p at h
    rw [← h]
    ring
  have hZero (i : Index) : W * B 2 i p = 0 := by
    by_cases hj : j.type = .odd
    · have hOdd : v.OddAt D (angular j) a := by simpa only [hj,ite_true] using hRow
      have hw := hOdd.2.2.2.2.2
      change 2*r*radialSliceDeriv (angularSliceDeriv (fun q => q.2*s q)) a =
        radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv s q) a - radialSliceDeriv Z a at hw
      have hW : W = 0 := by
        unfold W
        rw [hw,hOdd.2.1]
        simp only [Pi.zero_apply,mul_zero]
        ring
      simp [hW]
    have hEven : v.EvenAt P positive j a := by simpa only [hj,ite_false] using hRow
    by_cases hDegree : 2 ≤ j.degree
    · have hlarge := seedMasterEven_angular_ge hDegree
      have hw := hEven.1.1 (show 2 < angular j by linarith)
      change 2*r*radialSliceDeriv (angularSliceDeriv (fun q => q.2*s q)) a =
        radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv s q) a + k*v.lapse a - radialSliceDeriv Z a at hw
      have hW : W = 0 := by unfold W; linarith only [hw]
      simp [hW]
    change W * seedMasterSphereTensor H j O 2 i p = 0
    rw [seedMasterSphere_evenTensor_low H hj (Nat.lt_of_not_ge hDegree) O 2 i]
    simp
  have hOff := seedRicci_angularOffDiag_of_chart T L A₁ A₂ C S a.1 a.2 hr hK₀ hK hE hM
  have hDiag := seedMaster_backRicciShape_of_chart T L A₁ A₂ C S a.1 a.2 hr hK₀ hK hE hM
  change (-2)*K a*Q 2 3 =
    2*d4 (d4 S 1) 0 p-2*d4 S 0 p/r -
      ((-E a/K a)*d4 (d4 S 1) 1 p +
        (-(slopeR E p/K a-E a*slopeR K p/(K a)^2)-2*(-E a/K a)/r)*d4 S 1 p +
        (2*(-E a/K a)/r^2-2*(-(slopeR E p/K a-E a*slopeR K p/(K a)^2))/r)*S p +
        d4 (d4 A₂ 1) 2 p + d4 (d4 A₁ 1) 3 p - 2*d4 (d4 L 2) 3 p) -
      2*(K a+(-E a/K a)+r*(-(slopeR E p/K a-E a*slopeR K p/(K a)^2)))*S p/r^2 at hOff
  change (-2)*K a*((Q 2 2-Q 3 3)/2) =
    2*d4 (d4 C 1) 0 p-2*d4 C 0 p/r -
      ((-E a/K a)*d4 (d4 C 1) 1 p +
        (-(slopeR E p/K a-E a*slopeR K p/(K a)^2)-2*(-E a/K a)/r)*d4 C 1 p +
        (2*(-E a/K a)/r^2-2*(-(slopeR E p/K a-E a*slopeR K p/(K a)^2))/r)*C p +
        d4 (d4 A₁ 1) 2 p - d4 (d4 A₂ 1) 3 p - (d4 (d4 L 2) 2 p-d4 (d4 L 3) 3 p)) -
      2*(K a+(-E a/K a)+r*(-(slopeR E p/K a-E a*slopeR K p/(K a)^2)))*C p/r^2 at hDiag
  change 2*d4 (d4 S 1) 0 p-2*d4 S 0 p/r = _ at hStime
  change d*d4 (d4 S 1) 1 p+(k/r-3*V/r^2)*d4 S 1 p+(4*V/r^3-2*k/r^2)*S p = _ at hSrad
  change 2*d4 (d4 C 1) 0 p-2*d4 C 0 p/r = _ at hCtime
  change d*d4 (d4 C 1) 1 p+(k/r-3*V/r^2)*d4 C 1 p+(4*V/r^3-2*k/r^2)*C p = _ at hCrad
  rw [hd,hdr,hDR,hDC,hBG,hStime,hSrad,add_assoc _ (d4 (d4 A₂ 1) 2 p),hShift23,hL23] at hOff
  rw [hd,hdr,hDR,hDC,hBG,hCtime,hCrad,add_sub_assoc _ (d4 (d4 A₁ 1) 2 p),hShift22,hL22] at hDiag
  have hRic23 : Q 2 3 = 0 := by
    have hEq : (2*k)*Q 2 3 = W*B 2 3 p := by
      change (-2)*(-k)*Q 2 3 = _ at hOff
      unfold W
      linear_combination hOff
    rw [hZero 3] at hEq
    exact (mul_eq_zero.mp hEq).resolve_left (mul_ne_zero (by norm_num) hk)
  have hRicDiag : Q 2 2 = Q 3 3 := by
    have hEq : k*(Q 2 2-Q 3 3) = W*B 2 2 p := by
      change (-2)*(-k)*((Q 2 2-Q 3 3)/2) = _ at hDiag
      unfold W
      linear_combination hDiag
    rw [hZero 2] at hEq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hk)
  have hφ := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hpD)).differentiableAt_one
  have hφZero (i : Index) (hi : i = 2 ∨ i = 3) : d4 (D.φ ∘ base) i p = 0 := by
    have hDir : flatRicci_directions i = 0 := by rcases hi with rfl | rfl <;> rfl
    change d4 (fun q => D.φ (base q)) i p = 0
    rw [seedMasterChart_base_d4 hφ,hDir,map_zero]
  have hQ (i l : Index) (hi : i = 2 ∨ i = 3) (hl : l = 2 ∨ l = 3) : R i l = Q i l := by
    change metricScalarRicciVariation c.gamma (seedRicciArealMetric D)
      (pullMetric Y (v.metric P H j).1) (D.φ ∘ base) ((v.metric P H j).2 ∘ Y) p i l = _
    rw [hRes i l]
    change metricScalarRicciVariation c.gamma (seedRicciArealMetric D) M
      (D.φ ∘ base) (fun q => v.scalar (base q) * f q) p i l = _
    simp only [metricScalarRicciVariation,hφZero i hi,hφZero l hl,mul_zero,zero_mul,add_zero,sub_zero,Q]
  rw [hQ 2 3 (.inl rfl) (.inr rfl),hQ 2 2 (.inl rfl) (.inl rfl),hQ 3 3 (.inr rfl) (.inr rfl)]
  exact ⟨hRic23,hRicDiag⟩

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
