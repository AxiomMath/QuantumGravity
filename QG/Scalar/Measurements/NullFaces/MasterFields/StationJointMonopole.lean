import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotential

/-! The regular monopole coefficient expressed in joint slice data. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleD monopoleG monopoleK from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMaster_lowBasePotential seedMaster_lowBasePotential_eq
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotentialBase

/-- The explicit regular part of the monopole coefficient. -/
def stationJointMono (c : Constants) (k F U k₂ d₂ f₁ : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  let base := -(k₂ p-d₂ p) + c.gamma/2 * (2*U p-(1+p.2^2*d₂ p)*F p) *
    (p.2 * radialSliceDeriv F p + F p)
  let m := radialSliceDeriv U p / U p
  let b := c.gamma/2 * F p * U p - 2*p.2 * angularSliceDeriv k₂ p / k p -
    2 * angularSliceDeriv f₁ p / U p - p.2*d₂ p*m
  (-base) + 2*(k₂ p-d₂ p) - 2*p.2*d₂ p*m + 2*m^2 + 2*(1+p.2*m)*b

/-- Local slice reads identify the monopole remainder with the joint formula. -/
theorem stationJointMonopole {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch)
    {k F U k₂ d₂ f₁ : QuotientPoint → ℝ}
    (hk₂ : ContDiffAt ℝ ∞ k₂ p) (hf₁ : ContDiffAt ℝ ∞ f₁ p)
    (hne : U p ≠ 0)
    (hRead : ∀ᶠ q in 𝓝 p, P.fields.k q = k q ∧
      radialSliceDeriv P.fields.φ q = F q ∧ angularSliceDeriv P.fields.φ q = U q ∧
      k q = 1 + q.2^2 * k₂ q ∧ P.fields.V q = q.2 + q.2^3 * d₂ q ∧ F q - U q = q.2 * f₁ q) :
    seedMonopolePotential P p + 2 * P.fields.k p / p.2^2 = stationJointMono c k F U k₂ d₂ f₁ p := by
  let A := angularSliceDeriv P.fields.φ
  let B := radialSliceDeriv P.fields.φ
  have hpP : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  have hOpen := P.open_u.prod P.open_s
  have hAt := hOpen.mem_nhds hpP
  have hφ := P.fields.smooth.2.2
  have hA : DifferentiableAt ℝ A p :=
    ((seedUpper_sliceSmooth hOpen hφ).1.contDiffAt hAt).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B p :=
    ((seedUpper_sliceSmooth hOpen hφ).2.contDiffAt hAt).differentiableAt (by simp)
  have hRadial : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hAngular : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hAread : A =ᶠ[𝓝 p] U := hRead.mono fun _ h => h.2.2.1
  have hBread : B =ᶠ[𝓝 p] F := hRead.mono fun _ h => h.2.1
  have hAr : radialSliceDeriv A p = radialSliceDeriv U p :=
    (hAread.comp_tendsto hRadial).deriv_eq
  have hBr : radialSliceDeriv B p = radialSliceDeriv F p :=
    (hBread.comp_tendsto hRadial).deriv_eq
  obtain ⟨hk,hFp,hUp,hkEq,hV,_⟩ := hRead.self_of_nhds
  obtain ⟨hD,hBase⟩ := seedMaster_lowBasePotential_eq P hχ hz hpP hr (hk.trans hkEq) hV
  have hkne : k p ≠ 0 := hk ▸ (P.fields.k_pos p hpP).ne'
  have hku : angularSliceDeriv P.fields.k p = p.2^2 * angularSliceDeriv k₂ p := by
    have hEq : P.fields.k =ᶠ[𝓝 p] fun q => 1 + q.2^2 * k₂ q :=
      hRead.mono fun _ h => h.1.trans h.2.2.2.1
    have hDeriv := seedUpper_sliceU (hk₂.differentiableAt (by simp))
    calc
      angularSliceDeriv P.fields.k p =
          deriv (fun u => 1 + p.2^2 * k₂ (u,p.2)) p.1 :=
        (hEq.comp_tendsto hAngular).deriv_eq
      _ = _ := ((hDeriv.const_mul (p.2^2)).const_add 1).deriv
  have hMixed : angularSliceDeriv A p = radialSliceDeriv A p - p.2 * angularSliceDeriv f₁ p := by
    have hEq : (fun q => B q - A q) =ᶠ[𝓝 p] fun q => q.2 * f₁ q := by
      filter_upwards [hRead] with q ⟨_,hFq,hUq,_,_,hDiff⟩
      change B q = F q at hFq
      change A q = U q at hUq
      rw [hFq,hUq]
      exact hDiff
    have hf := seedUpper_sliceU (hf₁.differentiableAt (by simp))
    have h := ((seedUpper_sliceU hB).sub (seedUpper_sliceU hA)).deriv.symm.trans
      ((hEq.comp_tendsto hAngular).deriv_eq.trans (hf.const_mul p.2).deriv)
    have hComm : radialSliceDeriv A p = angularSliceDeriv B p :=
      seedSlice_mixed ((hφ.contDiffAt hAt).of_le (by simp))
    linarith only [h,hComm]
  have hGr : radialSliceDeriv (monopoleG P) p = A p + p.2 * radialSliceDeriv A p := by
    have h := (hasDerivAt_id' p.2).fun_mul (seedUpper_sliceR hA)
    change deriv (fun r => r * A (p.1,r)) p.2 = _
    simpa only [one_mul] using h.deriv
  have hGu : angularSliceDeriv (monopoleG P) p = p.2 * angularSliceDeriv A p :=
    ((seedUpper_sliceU hA).const_mul p.2).deriv
  have hPole : 2 * P.fields.k p / p.2^2 =
      2 * (1 + p.2^2 * d₂ p) / p.2^2 + 2 * (k₂ p - d₂ p) := by
    rw [hk.trans hkEq]
    field_simp [hr.ne']
    ring
  change -monopoleK P p + 2 * radialSliceDeriv (monopoleG P) p *
    (c.gamma / 2 * B p - 2 * angularSliceDeriv P.fields.k p / (P.fields.k p * monopoleG P p) +
      2 * angularSliceDeriv (monopoleG P) p / (monopoleG P p)^2 -
      monopoleD P p * radialSliceDeriv (monopoleG P) p / (monopoleG P p)^2) +
    2 * P.fields.k p / p.2^2 = stationJointMono c k F U k₂ d₂ f₁ p
  rw [hPole,hBase,hD,hku,hGr,hGu,hMixed]
  dsimp only [A,B] at hAr hBr
  dsimp only [stationJointMono,seedMaster_lowBasePotential,monopoleG,A,B]
  rw [hAr,hBr,hFp,hUp,hk]
  field_simp [hr.ne',hkne,hne]
  ring

end QG.Scalar.Measurements.Stations
