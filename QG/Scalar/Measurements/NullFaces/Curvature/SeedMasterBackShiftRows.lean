import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShiftAlgebraDefs
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShapeJets
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialJets
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRicciTimeShift
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransportChart

/-! The two mixed time-angular Einstein rows in separated harmonics.
The vector coefficient includes the curl of the axial shift. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry.ADM (d4_comm_at)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private base pole_coords slopeR slopeU from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation flatRicci_directions
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private angularSliceDeriv angularSliceDeriv_eq radialSliceDeriv radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem timeShift_jet {p : Four} {g : QuotientPoint → ℝ} {f : Function4}
    (hg : ContDiffAt ℝ 2 g (base p)) (hf : ContDiffAt ℝ 2 f p)
    (h0 : d4 f 0 p = 0) (h1 : d4 f 1 p = 0) (h01 : d4 (d4 f 0) 1 p = 0) :
    d4 (d4 (fun q => g (base q) * f q) 0) 1 p =
      radialSliceDeriv (angularSliceDeriv g) (base p) * f p := by
  have h : ContDiffAt ℝ 2 (fun q => g (base q) * f q) p :=
    (hg.comp p (seedMasterChart_base_contDiff.contDiffAt.of_le (by decide))).mul hf
  rw [d4_comm_at h 0 1]
  exact seedMaster_backShape_timeRadialJet hg hf h0 h1 h01

/-- Split the physical row into the vector harmonic and the gradient of
the scalar harmonic, before substituting the temporal momentum equation. -/
theorem metric_timeAngular_rows (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a) :
    let D := P.realize hχ hz
    let p := facePastArealPole a.1 a.2
    let V := seedMasterBackResidual D (v.metric P H j) O p
    ∀ i : Index, i = 2 ∨ i = 3 →
      V 0 i - D.V a/a.2 * V 1 i =
        v.timeAngularVector D j a * seedMasterSphereVector H j O i p +
        v.timeAngularScalar D a * d4 (seedMasterSphereScalar H j O) i p := by
  intro D p V
  let K (q : QuotientPoint) := -D.k q
  let E (q : QuotientPoint) := D.k q * (D.V q/q.2)
  let d := E a/K a
  let Y := seedMasterSphereScalar H j O
  let F := seedMasterSphereVector H j O
  let C₀ := seedMasterSphereTensor H j O 2 2
  let S₀ := seedMasterSphereTensor H j O 2 3
  let T (q : Four) := v.chartTime D (base q) * Y q
  let L (q : Four) := v.chartLapse D (base q) * Y q
  let A (q : Four) := v.chartShift (base q) * F 2 q
  let B (q : Four) := v.chartShift (base q) * F 3 q
  let C (q : Four) := v.chartShear (base q) * C₀ q
  let S (q : Four) := v.chartShear (base q) * S₀ q
  let m := flatBondiVariation T L A B C S
  let ψ (q : Four) := v.scalar (base q) * Y q
  let Φ := D.φ ∘ base
  let R := ricciVariation (seedRicciArealMetric D) m p
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hp : base p ∈ D.patch := hb.symm ▸ ha
  have hvp : v.SmoothAt (base p) := hb.symm ▸ hv
  have hr := (D.chart.2.2.2 _ ha).2.1.ne'
  have hk := (D.chart.2.2.2 _ ha).1.ne'
  have hKne : K a ≠ 0 := neg_ne_zero.mpr hk
  have hd : d = -(D.V a/a.2) := by
    dsimp only [d,E,K]
    rw [div_neg,mul_div_cancel_left₀ _ hk]
  obtain ⟨hK,hE,_,_⟩ := P.seedMasterChart_background hχ hz hp
  have hKu : slopeU K p = angularSliceDeriv K a := by
    rw [slopeU,← angularSliceDeriv_eq (hK.differentiableAt two_ne_zero),hb]
  have hKr : slopeR K p = radialSliceDeriv K a := by
    rw [slopeR,← radialSliceDeriv_eq (hK.differentiableAt two_ne_zero),hb]
  have hEr : slopeR E p = radialSliceDeriv E a := by
    rw [slopeR,← radialSliceDeriv_eq (hE.differentiableAt two_ne_zero),hb]
  obtain ⟨hm,hRes⟩ := v.metric_chart_residual P hχ hz H j O hp hvp
  have hM : ContDiffAt ℝ 2 m p := hm
  obtain ⟨ht,hl,hU,hX⟩ := v.chart_coefficients_smooth P hχ hz hp hvp
  have hy : ContDiffAt ℝ 2 Y p :=
    (seedMasterSphereScalar_contDiff H j O).contDiffAt.of_le (by decide)
  obtain ⟨hF₂,hF₃⟩ := seedMasterSphereVector_contDiffAt H j O p
  obtain ⟨hC,hS⟩ := seedMasterSphereTensor_contDiffAt H j O p
  have hY₀ {i : Index} (hi : i = 0 ∨ i = 1) (k : Index) :
      d4 Y i p = 0 ∧ d4 (d4 Y i) k p = 0 :=
    ⟨(seedMasterSphereScalar_baseJets H j O p hi k).1,
      (seedMasterSphereScalar_baseJets H j O p hi k).2.1⟩
  have hF₀ (l : Index) {i : Index} (hi : i = 0 ∨ i = 1) (k : Index) :
      d4 (F l) i p = 0 ∧ d4 (d4 (F l) i) k p = 0 :=
    ⟨(seedMasterSphereVector_baseJets H j O l p hi k).1,
      (seedMasterSphereVector_baseJets H j O l p hi k).2.1⟩
  have hS₀ (l : Index) {i : Index} (hi : i = 0 ∨ i = 1) (k : Index) :
      let f := seedMasterSphereTensor H j O 2 l
      d4 f i p = 0 ∧ d4 (d4 f i) k p = 0 :=
    ⟨(seedMasterSphereTensor_baseJets H j O 2 l p hi k).1,
      (seedMasterSphereTensor_baseJets H j O 2 l p hi k).2.1⟩
  have hT := seedMasterBackRadial_separatedJets ht hy (hY₀ (.inr rfl))
  have hL := seedMasterBackRadial_separatedJets hl hy (hY₀ (.inr rfl))
  have hLu := seedMasterBackTime_separatedJets hl hy (hY₀ (.inl rfl))
  have hA := seedMasterBackRadial_separatedJets hU hF₂ (hF₀ 2 (.inr rfl))
  have hB := seedMasterBackRadial_separatedJets hU hF₃ (hF₀ 3 (.inr rfl))
  have hAu := seedMasterBackTime_separatedJets hU hF₂ (hF₀ 2 (.inl rfl))
  have hBu := seedMasterBackTime_separatedJets hU hF₃ (hF₀ 3 (.inl rfl))
  have hAur := timeShift_jet hU hF₂ (hF₀ 2 (.inl rfl) 1).1 (hF₀ 2 (.inr rfl) 0).1
    (hF₀ 2 (.inl rfl) 1).2
  have hBur := timeShift_jet hU hF₃ (hF₀ 3 (.inl rfl) 1).1 (hF₀ 3 (.inr rfl) 0).1
    (hF₀ 3 (.inl rfl) 1).2
  have hCr := seedMasterBackRadial_separatedJets hX hC (hS₀ 2 (.inr rfl))
  have hSr := seedMasterBackRadial_separatedJets hX hS (hS₀ 3 (.inr rfl))
  have hCu := seedMasterBackTime_separatedJets hX hC (hS₀ 2 (.inl rfl))
  have hSu := seedMasterBackTime_separatedJets hX hS (hS₀ 3 (.inl rfl))
  have hψ := seedMasterBackRadial_separatedJets (hvp.2.1.of_le (by decide)) hy (hY₀ (.inr rfl))
  have hφ := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hp)).differentiableAt_one
  have hΦ₀ : d4 Φ 0 p = angularSliceDeriv D.φ a := by
    change d4 (fun q => D.φ (base q)) 0 p = _
    rw [seedMasterChart_base_d4 hφ,show flatRicci_directions 0 = (1,0) from rfl,
      ← angularSliceDeriv_eq hφ,hb]
  have hΦ₁ : d4 Φ 1 p = radialSliceDeriv D.φ a := by
    change d4 (fun q => D.φ (base q)) 1 p = _
    rw [seedMasterChart_base_d4 hφ,show flatRicci_directions 1 = (0,1) from rfl,
      ← radialSliceDeriv_eq hφ,hb]
  have hEntry (i l : Index) : V i l =
      R i l - c.gamma/2*(d4 ψ i p*d4 Φ l p+d4 Φ i p*d4 ψ l p) := hRes i l
  obtain ⟨hRic₂,hRic₃⟩ := seedMaster_backRicciTimeShift_of_chart T L A B C S a.1 a.2 hr
    hKne (hb ▸ hK) (hb ▸ hE) hM
  change R 0 2 + d*R 1 2 = _ at hRic₂
  change R 0 3 + d*R 1 3 = _ at hRic₃
  have h₂ : (2 : Index) = 2 ∨ (2 : Index) = 3 := .inl rfl
  have h₃ : (3 : Index) = 2 ∨ (3 : Index) = 3 := .inr rfl
  obtain ⟨hDiv₂,hDiv₃⟩ := seedMasterSphere_tensor_div_atPole H j O a.1 a.2
  obtain ⟨hCurl₂,hCurl₃⟩ := seedMasterSphere_vector_curlCurl_atPole H j O a.1 a.2
  have hC₂ : d4 (d4 B 2) 3 p - d4 (d4 A 3) 3 p =
      v.chartShift a * ((if j.type = .odd then 4*angular j else 0) * F 2 p) := by
    rw [(hB.2.2 3 h₃).2.2 2 h₂,(hA.2.2 3 h₃).2.2 3 h₃,← mul_sub,hCurl₂,hb]
    simp only [ite_mul,zero_mul,F,p]
  have hC₃ : d4 (d4 A 2) 3 p - d4 (d4 B 2) 2 p =
      v.chartShift a * ((if j.type = .odd then 4*angular j else 0) * F 3 p) := by
    have hAs : ContDiffAt ℝ 2 A p :=
      (hU.comp p (seedMasterChart_base_contDiff.contDiffAt.of_le (by decide))).mul hF₂
    rw [d4_comm_at hAs 2 3,(hA.2.2 2 h₂).2.2 3 h₃,(hB.2.2 2 h₂).2.2 2 h₂,
      ← mul_sub,hCurl₃,hb]
    simp only [ite_mul,zero_mul,F,p]
  rw [hC₂,hKu,hKr,hEr,hAu.1,hAur,hA.1,(hT.2.2 2 h₂).2.1,hLu.2 2 h₂,
    (hL.2.2 2 h₂).1,hCu.2 2 h₂,hSu.2 3 h₃,(hCr.2.2 2 h₂).2.1,(hSr.2.2 3 h₃).2.1,
    (hCr.2.2 2 h₂).1,(hSr.2.2 3 h₃).1,show A p = v.chartShift a*F 2 p by simp only [A,hb],hb] at hRic₂
  rw [hC₃,hKu,hKr,hEr,hBu.1,hBur,hB.1,(hT.2.2 3 h₃).2.1,hLu.2 3 h₃,
    (hL.2.2 3 h₃).1,hSu.2 2 h₂,hCu.2 3 h₃,(hSr.2.2 2 h₂).2.1,(hCr.2.2 3 h₃).2.1,
    (hSr.2.2 2 h₂).1,(hCr.2.2 3 h₃).1,show B p = v.chartShift a*F 3 p by simp only [B,hb],hb] at hRic₃
  rw [eq_sub_iff_add_eq.mpr hDiv₂] at hRic₂
  rw [sub_eq_iff_eq_add.mp hDiv₃] at hRic₃
  intro i hi
  have hΦi : d4 Φ i p = 0 := by
    change d4 (fun q => D.φ (base q)) i p = _
    have hDir : flatRicci_directions i = 0 := by rcases hi with rfl | rfl <;> rfl
    rw [seedMasterChart_base_d4 hφ,hDir,map_zero]
  rw [sub_eq_add_neg,← neg_mul,← hd,hEntry,hEntry,hΦi,hΦ₀,hΦ₁,(hψ.2.2 i hi).1,hb]
  dsimp only [timeAngularVector,timeAngularScalar]
  rcases hi with rfl | rfl
  · linear_combination hRic₂
  · linear_combination hRic₃

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
