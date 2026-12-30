import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialRows

/-! Vanishing of the radial and angular-trace Einstein rows of a physical column. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Fields QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular sphereGradient)
open QG.Scalar.Geometry.Gauge (pullMetric)
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private base stereo from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "R" => radialSliceDeriv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem metric_radialTrace_zero (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (positive : Bool) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a)
    (hRows : if j.type = .odd then v.OddAt (P.realize hχ hz) (angular j) a
      else v.EvenAt P positive j a)
    (hFlat : positive = false → j.degree < 2 → (P.realize hχ hz).φ =ᶠ[𝓝 a] 0) :
    let D := P.realize hχ hz
    let p := facePastArealPole a.1 a.2
    let Y := flatRicci_chart D.q O
    let V := metricScalarRicciVariation c.gamma (seedRicciArealMetric D)
      (pullMetric Y (v.metric P H j).1) (D.φ ∘ base) ((v.metric P H j).2 ∘ Y) p
    V 1 1 = 0 ∧ V 1 2 = 0 ∧ V 1 3 = 0 ∧ V 2 2 + V 3 3 = 0 := by
  intro D p Y V
  let y := seedMasterSphereScalar H j O
  let F := seedMasterSphereVector H j O
  let r := a.2
  let k := D.k a
  let f := R D.φ a
  let d := angular j
  let A := -R v.lapse a + 2*v.lapse a/r - c.gamma*f*v.scalar a
  let B := R (seedMasterOddQ D v.shift) a/r^2 - (d-2)*R v.shear a
  let W := R (fun q => q.2^4*v.shift q) a
  have hr : r ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hk : k ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  have hMode : (2*R v.lapse a/r-c.gamma*f*R v.scalar a = 0) ∧
      (∀ i : Index, A*d4 y i p+B*F i p = 0) ∧
      (-2*(R v.clock a-k*v.lapse a)/k+d*v.lapse a +
        if j.type = .odd then 0 else d*(d-2)*v.shear a-d*W/(k*r^2)) = 0 := by
    by_cases hj : j.type = .odd
    · have ho := hRows
      rw [ite_eq_left hj] at ho
      obtain ⟨hψ,hℓ,hw,_,hQ,_⟩ := ho
      have hB : B = 0 := by
        change R (seedMasterOddQ D v.shift) a/r^2 - (d-2)*R v.shear a = _
        rw [hQ]
        dsimp only [d,r]
        field_simp [show a.2 ≠ 0 from hr]
        ring
      have hA : A = 0 := by simp [A,hℓ,hψ,radialSliceDeriv]
      refine ⟨?_,fun i => by rw [hA,hB]; ring,?_⟩
      · simp [hℓ,hψ,radialSliceDeriv]
      · simp [hj,hℓ,hw,radialSliceDeriv]
    · have he := hRows
      rw [ite_eq_right hj] at he
      have hEvenF (i : Index) : F i = d4 y i := seedMasterSphere_evenVector_eq_d4 H hj O i
      have hc := he.2
      by_cases hLow : positive = false ∧ j.degree < 2
      · rw [ite_eq_left hLow] at hc
        obtain ⟨hs,hU,hℓ,hw⟩ := hc
        have hf : f = 0 := by
          change R D.φ a = 0
          rw [seedMasterReduced_radial_congr (hFlat hLow.1 hLow.2)]
          simp [radialSliceDeriv]
        have hA : A = 0 := by simp [A,hℓ,hf,radialSliceDeriv]
        have hB : B = 0 := by simp [B,seedMasterOddQ,hU,hs,radialSliceDeriv]
        have hW : W = 0 := by simp [W,hU,radialSliceDeriv]
        refine ⟨?_,fun i => by rw [hA,hB]; ring,?_⟩
        · simp [hℓ,hf,radialSliceDeriv]
        · simp [hj,hs,hℓ,hw,hW,radialSliceDeriv]
      · rw [ite_eq_right hLow] at hc
        by_cases h₀ : j.degree = 0
        · rw [ite_eq_left h₀] at hc
          obtain ⟨_,_,_,hL,hw,_⟩ := hc
          have hDeg : d = 0 := by simp [d,angular,h₀]
          have hF (i : Index) : F i p = 0 := by
            simp [F,seedMasterSphereVector,hj,seedSphere_zero_gradient H j h₀]
          have hDY (i : Index) : d4 y i p = 0 := by rw [← hEvenF i,hF i]
          have hl : R v.lapse a = c.gamma/2*r*f*R v.scalar a := hL
          have hClock : R v.clock a = k*v.lapse a := hw
          refine ⟨?_,fun i => by rw [hDY i,hF i]; ring,?_⟩
          · linear_combination (norm := (field_simp [hr]; ring)) (2/r)*hl
          · rw [ite_eq_right hj,hClock,hDeg]
            ring
        · rw [ite_eq_right h₀] at hc
          obtain ⟨_,_,hR,_⟩ := hc
          have hl : R v.lapse a = c.gamma/2*r*f*R v.scalar a := hR.1
          have hM : R (seedMasterOddQ D v.shift) a =
              r^2*R v.lapse a - 2*r*v.lapse a+(d-2)*r^2*R v.shear a+
                c.gamma*r^2*f*v.scalar a := hR.2.1
          have hC : 2*R v.clock a = (2+d)*k*v.lapse a +
              k*d*(d-2)*v.shear a-d*W/r^2 := hR.2.2
          have hAB : A+B = 0 := by
            dsimp only [A,B]
            linear_combination (norm := (field_simp [hr]; ring)) hM/r^2
          refine ⟨?_,fun i => ?_,?_⟩
          · linear_combination (norm := (field_simp [hr]; ring)) (2/r)*hl
          · rw [hEvenF i,← add_mul,hAB,zero_mul]
          · rw [ite_eq_right hj]
            linear_combination (norm := (field_simp [hr,hk]; ring)) -hC/k
  obtain ⟨h11,hMix,hTrace⟩ := v.metric_radialTrace_rows P hχ hz H j O ha hv
  have h11' : V 1 1 = (2*R v.lapse a/r-c.gamma*f*R v.scalar a)*y p := h11
  have hMix' (i : Index) (hi : i = 2 ∨ i = 3) : 2*V 1 i = A*d4 y i p+B*F i p := hMix i hi
  have hTr' : (V 2 2+V 3 3)/4 =
      (-2*(R v.clock a-k*v.lapse a)/k+d*v.lapse a +
        if j.type = .odd then 0 else d*(d-2)*v.shear a-d*W/(k*r^2))*y p := hTrace
  rw [hMode.1,zero_mul] at h11'
  have h₂ := (hMix' 2 (.inl rfl)).trans (hMode.2.1 2)
  have h₃ := (hMix' 3 (.inr rfl)).trans (hMode.2.1 3)
  rw [hMode.2.2,zero_mul] at hTr'
  exact ⟨h11',by linarith,by linarith,by linarith⟩

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
