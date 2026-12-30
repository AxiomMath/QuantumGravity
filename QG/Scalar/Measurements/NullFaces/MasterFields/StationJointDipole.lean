import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowPotentials

/-! The remainder of the dipole potential in supplied local coefficient factors. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG monopoleK monopoleMu from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMaster_lowBasePotential seedMaster_lowBasePotential_eq
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotentialBase

set_option autoImplicit false

/-- The dipole potential after removing its inverse-square term. -/
def stationJointDip (c : Constants) (k F U k₂ d₂ W : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  let base := -(k₂ p-d₂ p) + c.gamma/2 * (2*U p-(1+p.2^2*d₂ p)*F p) *
    (p.2 * radialSliceDeriv F p + F p)
  let g := fun q : QuotientPoint => q.2 * U q * F q
  let m := fun q => radialSliceDeriv W q / W q
  let S := fun q : QuotientPoint => 5*q.2*d₂ q + (1+q.2^2*d₂ q) * m q
  let T := fun q => c.gamma * g q / 2 - angularSliceDeriv k q / k q
  base + c.gamma * (radialSliceDeriv g p + U p * F p) +
    2 * radialSliceDeriv S p - 4 * angularSliceDeriv m p - 4 * radialSliceDeriv T p + 10*k₂ p

/-- The local factors identify the remainder at each point of the positive chart. -/
theorem stationJointDipole {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (L : SeedMasterLowChart P) {p : QuotientPoint} (hp : p ∈ L.positive)
    {k F U k₂ d₂ W : QuotientPoint → ℝ}
    (hd₂ : ContDiffAt ℝ ∞ d₂ p) (hw : ContDiffAt ℝ ∞ W p) (hne : W p ≠ 0)
    (hRead : ∀ᶠ q in 𝓝 p, P.fields.k q = k q ∧
      radialSliceDeriv P.fields.φ q = F q ∧ angularSliceDeriv P.fields.φ q = U q ∧
      k q = 1 + q.2^2 * k₂ q ∧ P.fields.V q = q.2 + q.2^3 * d₂ q ∧
      seedMasterDipolePivot P q = q.2^5 * W q) :
    seedMasterPolarPotential P 2 p 1 1 + 12 * P.fields.k p / p.2^2 =
      stationJointDip c k F U k₂ d₂ W p := by
  let base := -(k₂ p-d₂ p) + c.gamma/2 * (2*U p-(1+p.2^2*d₂ p)*F p) *
    (p.2 * radialSliceDeriv F p + F p)
  let g (q : QuotientPoint) := q.2 * U q * F q
  let m (q : QuotientPoint) := radialSliceDeriv W q / W q
  let S (q : QuotientPoint) := 5*q.2*d₂ q + (1+q.2^2*d₂ q) * m q
  let T (q : QuotientPoint) := c.gamma * g q / 2 - angularSliceDeriv k q / k q
  let w := seedMasterDipolePivot P
  let logPivot (q : QuotientPoint) := radialSliceDeriv w q / w q
  let gRaw (q : QuotientPoint) := monopoleG P q * radialSliceDeriv P.fields.φ q
  let TRaw (q : QuotientPoint) := c.gamma * monopoleG P q * radialSliceDeriv P.fields.φ q / 2 -
    angularSliceDeriv P.fields.k q / P.fields.k q
  have hr : 0 < p.2 := hp.2.2
  have hPatch : p ∈ P.U ×ˢ P.S := L.sub ⟨hp.1, hp.2.1⟩
  have hPositive : ∀ᶠ q : QuotientPoint in 𝓝 p, 0 < q.2 :=
    continuous_snd.continuousAt.tendsto (Ioi_mem_nhds hr)
  have hSlices {q : QuotientPoint} {A B : QuotientPoint → ℝ} (h : A =ᶠ[𝓝 q] B) :
      radialSliceDeriv A q = radialSliceDeriv B q ∧
        angularSliceDeriv A q = angularSliceDeriv B q := by
    have hRadial : Tendsto (fun r : ℝ => (q.1,r)) (𝓝 q.2) (𝓝 q) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hAngular : Tendsto (fun u : ℝ => (u,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ⟨(h.comp_tendsto hRadial).deriv_eq, (h.comp_tendsto hAngular).deriv_eq⟩
  have hW : w =ᶠ[𝓝 p] fun q => q.2^5 * W q := hRead.mono fun _ hq => hq.2.2.2.2.2
  have hWNear : ∀ᶠ q in 𝓝 p, W q ≠ 0 :=
    hw.continuousAt.tendsto (isClosed_singleton.isOpen_compl.mem_nhds hne)
  have hW₁ : ContDiffAt ℝ 1 W p := hw.of_le (by simp)
  have hWDiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ W q :=
    (hW₁.eventually (by simp)).mono fun _ hq => hq.differentiableAt_one
  have hLog : logPivot =ᶠ[𝓝 p] fun q => 5 / q.2 + m q := by
    filter_upwards [hW.eventuallyEq_nhds, hPositive, hWNear, hWDiff] with q hq hqr hqW hdW
    have hDeriv : radialSliceDeriv w q = 5 * q.2^4 * W q + q.2^5 * radialSliceDeriv W q := by
      refine (hSlices hq).1.trans ?_
      change deriv (fun r => r^5 * W (q.1,r)) q.2 = _
      simpa using (((hasDerivAt_id' q.2).pow 5).fun_mul (seedUpper_sliceR hdW)).deriv
    change radialSliceDeriv w q / w q = 5 / q.2 + m q
    rw [hDeriv, hq.eq_of_nhds]
    dsimp only [m]
    field_simp [hqr.ne', hqW]
  have hD : monopoleD P =ᶠ[𝓝 p] fun q => 1 + q.2^2 * d₂ q := by
    filter_upwards [hRead, hPositive] with q hq hqr
    obtain ⟨_, _, _, _, hV, _⟩ := hq
    change P.fields.V q / q.2 = _
    rw [hV]
    field_simp [hqr.ne']
  have hProduct : (fun q => monopoleD P q * logPivot q) =ᶠ[𝓝 p] fun q => 5 / q.2 + S q := by
    filter_upwards [hD, hLog, hPositive] with q hDq hLq hqr
    rw [hDq, hLq]
    dsimp only [S]
    field_simp [hqr.ne']
    ring
  have hW₂ : ContDiffAt ℝ (1 + 1 : ℕ) W p := hw.of_le (by simp)
  have hm : ContDiffAt ℝ 1 m p := (radialSliceDeriv_contDiffAt (m := 1) hW₂).div hW₁ hne
  have hd : ContDiffAt ℝ 1 d₂ p := hd₂.of_le (by simp)
  have hS : ContDiffAt ℝ 1 S p :=
    (((contDiffAt_const (c := (5 : ℝ))).mul contDiffAt_snd).mul hd).add
      ((contDiffAt_const.add ((contDiffAt_snd.pow 2).mul hd)).mul hm)
  have hRadial : radialSliceDeriv (fun q => monopoleD P q * logPivot q) p =
      -5 / p.2^2 + radialSliceDeriv S p := by
    refine (hSlices hProduct).1.trans ?_
    change deriv (fun r => 5 / r + S (p.1,r)) p.2 = _
    have hPole := (hasDerivAt_const p.2 (5 : ℝ)).fun_div (hasDerivAt_id' p.2) hr.ne'
    simpa only [zero_mul, mul_one, zero_sub] using
      (hPole.fun_add (seedUpper_sliceR hS.differentiableAt_one)).deriv
  have hAngular : angularSliceDeriv logPivot p = angularSliceDeriv m p := by
    refine (hSlices hLog).2.trans ?_
    change deriv (fun u => 5 / p.2 + m (u,p.2)) p.1 = _
    exact ((seedUpper_sliceU hm.differentiableAt_one).const_add (5 / p.2)).deriv
  obtain ⟨hkP, hFP, hUP, hkFactor, hV, _⟩ := hRead.self_of_nhds
  have hk : P.fields.k =ᶠ[𝓝 p] k := hRead.mono fun _ hq => hq.1
  have hF : radialSliceDeriv P.fields.φ =ᶠ[𝓝 p] F := hRead.mono fun _ hq => hq.2.1
  have hg : gRaw =ᶠ[𝓝 p] g := by
    filter_upwards [hRead] with q hq
    obtain ⟨_, hFq, hUq, _⟩ := hq
    simp only [gRaw, monopoleG, g, hFq, hUq]
  have hkAngular : angularSliceDeriv P.fields.k =ᶠ[𝓝 p] angularSliceDeriv k :=
    hk.eventuallyEq_nhds.mono fun _ hq => (hSlices hq).2
  have hT : TRaw =ᶠ[𝓝 p] T := by
    filter_upwards [hg, hk, hkAngular] with q hgq hkq hDq
    dsimp only [TRaw, T]
    rw [hkq, hDq, mul_assoc c.gamma]
    change c.gamma * gRaw q / 2 - _ = _
    rw [hgq]
  have hkFull : P.fields.k p = 1 + p.2^2 * k₂ p := hkP.trans hkFactor
  have hBase : seedHighPolarK P 2 p 1 1 + 2 * P.fields.k p / p.2^2 = base := by
    have hRow : seedHighPolarK P 2 p 1 1 + 2 * P.fields.k p / p.2^2 = monopoleK P p := by
      simp only [seedHighPolarK, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        monopoleK, monopoleMu]
      ring
    rw [hRow, (seedMaster_lowBasePotential_eq P hχ hz hPatch hr hkFull hV).2]
    simp only [seedMaster_lowBasePotential, base, hUP, hFP, (hSlices hF).1]
  have hSpeed : 10 * P.fields.k p / p.2^2 - 10 / p.2^2 = 10 * k₂ p := by
    rw [hkFull]
    field_simp [hr.ne']
    ring
  have hPotential := P.seedMaster_dipolePotential hχ hz hPatch hr (L.det_unit hp)
  change seedMasterPolarPotential P 2 p 1 1 = seedHighPolarK P 2 p 1 1 +
      c.gamma * (radialSliceDeriv gRaw p + angularSliceDeriv P.fields.φ p * radialSliceDeriv P.fields.φ p) +
      2 * radialSliceDeriv (fun q => monopoleD P q * logPivot q) p -
      4 * angularSliceDeriv logPivot p - 4 * radialSliceDeriv TRaw p at hPotential
  change _ = base + c.gamma * (radialSliceDeriv g p + U p * F p) +
    2 * radialSliceDeriv S p - 4 * angularSliceDeriv m p - 4 * radialSliceDeriv T p + 10 * k₂ p
  rw [hPotential, (hSlices hg).1, (hSlices hT).1, hRadial, hAngular, hUP, hFP, ← hBase, ← hSpeed]
  ring

end QG.Scalar.Measurements.Stations
