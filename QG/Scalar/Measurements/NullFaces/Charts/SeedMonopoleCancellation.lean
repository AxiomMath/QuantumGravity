import QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCutJet

/-! Scalar `C₁` cancellation on the original signed seed chart. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed seedAreal_temporalJets from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def monopoleG (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  a.2 * angularSliceDeriv E.fields.φ a

private def monopoleD (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ := E.fields.V a / a.2

private def monopoleS (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  angularSliceDeriv E.fields.k a / E.fields.k a

private def monopoleD₁ (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  c.gamma / 2 * radialSliceDeriv E.fields.φ a

private def monopoleMu (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  let F := radialSliceDeriv E.fields.φ
  radialSliceDeriv F a + F a / a.2

private def monopoleK (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  let P₀ := 2 * monopoleG E a - E.fields.V a * radialSliceDeriv E.fields.φ a
  (-(radialSliceDeriv (monopoleD E) a)) / a.2 + c.gamma/2 * P₀ * monopoleMu E a

private def monopoleN (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  -(c.gamma/2) * monopoleMu E a

/-- The monopole restriction of the original `C₁ = C₀ − 2 G₁ Bᵀ`. -/
def seedMonopoleC₁ (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  let g := monopoleG E
  (-(g a)^2) * monopoleD₁ E a - 2 * angularSliceDeriv g a +
    monopoleD E a * radialSliceDeriv g a + 2 * (monopoleS E a * g a)

private theorem seedMonopole_coefficientsSmooth (E : SeedDiamondRawInputs e z τ b) :
    let P := E.U ×ˢ (E.S ∩ Ioi (0 : ℝ))
    ContDiffOn ℝ ∞ (monopoleD E) P ∧ ContDiffOn ℝ ∞ (monopoleG E) P ∧
    ContDiffOn ℝ ∞ (monopoleS E) P := by
  intro P
  have hP : IsOpen P := E.open_u.prod (E.open_s.inter isOpen_Ioi)
  have hSub : P ⊆ E.U ×ˢ E.S := fun _ ha => ⟨ha.1,ha.2.1⟩
  exact ⟨(E.fields.smooth.2.1.mono hSub).div contDiffOn_snd
      (fun a ha => (show 0 < a.2 from ha.2.2).ne'),
    contDiffOn_snd.mul (seedUpper_sliceSmooth hP (E.fields.smooth.2.2.mono hSub)).1,
    (seedUpper_sliceSmooth hP (E.fields.smooth.1.mono hSub)).1.div
      (E.fields.smooth.1.mono hSub) (fun a ha => (E.fields.k_pos a (hSub ha)).ne')⟩

private theorem seedMonopole_logSlope (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ × ℝ}
    (ha : a ∈ E.U ×ˢ E.S) (hr : 0 < a.2) :
    HasDerivAt (fun s => monopoleS E (a.1,s))
      (monopoleD₁ E a * (radialSliceDeriv (monopoleG E) a - monopoleG E a / a.2)) a.2 := by
  let S := monopoleS E
  let G := monopoleG E
  let U := angularSliceDeriv E.fields.φ
  let F := radialSliceDeriv E.fields.φ
  have hP := E.open_u.prod E.open_s
  have hH := hP.mem_nhds ha
  have hU := (seedUpper_sliceSmooth hP E.fields.smooth.2.2).1
  have hG := ((hasDerivAt_id' a.2).fun_mul (seedUpper_sliceR ((hU.contDiffAt hH).differentiableAt (by simp)))).deriv
  have hNear : ∀ᶠ s in 𝓝 a.2, (a.1,s) ∈ E.U ×ˢ E.S :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hH
  have hEq : (fun s => S (a.1,s)) =ᶠ[𝓝 a.2]
      fun s => angularSliceDeriv (fun p => Real.log (E.fields.k p)) (a.1,s) := by
    filter_upwards [hNear] with s hs
    exact (((seedUpper_sliceU ((E.fields.smooth.1.contDiffAt (hP.mem_nhds hs)).differentiableAt
      (by simp))).log (E.fields.k_pos (a.1,s) hs).ne').deriv).symm
  apply ((seedAreal_temporalJets E hχ hz ha hr).2.congr_of_eventuallyEq hEq).congr_deriv
  change c.gamma/2 * a.2 * F a * radialSliceDeriv U a =
    c.gamma/2 * F a * (radialSliceDeriv G a - G a / a.2)
  change radialSliceDeriv G a = 1 * U a + a.2 * radialSliceDeriv U a at hG
  rw [hG]
  dsimp only [G,monopoleG]
  field_simp [hr.ne']
  ring

private theorem seedMonopole_gaugeWave (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {u r : ℝ}
    (ha : (u,r) ∈ E.U ×ˢ E.S) (hr : 0 < r) :
    let G := monopoleG E
    let D := monopoleD E
    let S := monopoleS E
    2 * angularSliceDeriv (radialSliceDeriv G) (u,r) =
      radialSliceDeriv (fun p => D p * radialSliceDeriv G p) (u,r) +
      monopoleK E (u,r) * G (u,r) + monopoleN E (u,r) * (G (u,r))^2 +
      2 * radialSliceDeriv G (u,r) * S (u,r) := by
  intro G D S
  let K := E.fields.k
  let V := E.fields.V
  let U := angularSliceDeriv E.fields.φ
  let F := radialSliceDeriv E.fields.φ
  let μ := monopoleMu E
  let P := E.U ×ˢ E.S
  have hP : IsOpen P := E.open_u.prod E.open_s
  have hn := hP.mem_nhds ha
  have hK := E.fields.smooth.1
  have hV := E.fields.smooth.2.1
  have hφ := E.fields.smooth.2.2
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hP hφ
  have hUr := (seedUpper_sliceSmooth hP hU).2
  have hFr := (seedUpper_sliceSmooth hP hF).2
  have hFmix (p : ℝ × ℝ) (hp : p ∈ P) : angularSliceDeriv F p = radialSliceDeriv U p :=
    (seedSlice_mixed ((hφ.contDiffAt (hP.mem_nhds hp)).of_le (by simp))).symm
  have hGr (p : ℝ × ℝ) (hp : p ∈ P) : radialSliceDeriv G p = U p + p.2 * radialSliceDeriv U p := by
    change deriv (fun s => s * U (p.1,s)) p.2 = U p + p.2 * radialSliceDeriv U p
    simpa only [one_mul] using ((hasDerivAt_id' p.2).fun_mul
      (seedUpper_sliceR ((hU.contDiffAt (hP.mem_nhds hp)).differentiableAt (by simp)))).deriv
  have huNear : ∀ᶠ t in 𝓝 u, (t,r) ∈ P :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hn
  have hrNear : ∀ᶠ s in 𝓝 r, (u,s) ∈ P :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hn
  have hFr_u : angularSliceDeriv (radialSliceDeriv F) (u,r) = radialSliceDeriv (radialSliceDeriv U) (u,r) := by
    have he : (fun t => angularSliceDeriv F (u,t)) =ᶠ[𝓝 r] fun t => radialSliceDeriv U (u,t) :=
      hrNear.mono fun t ht => hFmix (u,t) ht
    exact (seedSlice_mixed ((hF.contDiffAt hn).of_le (by simp))).symm.trans he.deriv_eq
  have hμu : HasDerivAt (fun t => μ (t,r))
      (radialSliceDeriv (radialSliceDeriv U) (u,r) + radialSliceDeriv U (u,r)/r) u := by
    have hFru := seedUpper_sliceU ((hFr.contDiffAt hn).differentiableAt (by simp))
    have hFu := seedUpper_sliceU ((hF.contDiffAt hn).differentiableAt (by simp))
    rw [hFr_u] at hFru
    rw [hFmix (u,r) ha] at hFu
    exact hFru.add (hFu.div_const r)
  have hKu := seedUpper_sliceU ((hK.contDiffAt hn).differentiableAt (by simp))
  have hVu := seedUpper_sliceU ((hV.contDiffAt hn).differentiableAt (by simp))
  have hFu := seedUpper_sliceU ((hF.contDiffAt hn).differentiableAt (by simp))
  rw [hFmix (u,r) ha] at hFu
  have hWave : (fun t => 2 * radialSliceDeriv G (t,r)) =ᶠ[𝓝 u]
      fun t => K (t,r) * F (t,r) + V (t,r) * μ (t,r) := by
    filter_upwards [huNear] with t ht
    rw [hGr (t,r) ht]
    exact E.scalarWave hχ hz ht hr
  have hGr_u : 2 * angularSliceDeriv (radialSliceDeriv G) (u,r) =
      angularSliceDeriv K (u,r) * F (u,r) + K (u,r) * radialSliceDeriv U (u,r) +
      (angularSliceDeriv V (u,r) * μ (u,r) + V (u,r) *
        (radialSliceDeriv (radialSliceDeriv U) (u,r) + radialSliceDeriv U (u,r)/r)) := by
    have hBase := ((hKu.mul hFu).add (hVu.mul hμu)).congr_of_eventuallyEq hWave
    have hP' : IsOpen (E.U ×ˢ (E.S ∩ Ioi (0 : ℝ))) := E.open_u.prod (E.open_s.inter isOpen_Ioi)
    have hN := hP'.mem_nhds (show (u,r) ∈ E.U ×ˢ (E.S ∩ Ioi (0 : ℝ)) from ⟨ha.1,ha.2,hr⟩)
    have hGrSmooth := (seedUpper_sliceSmooth hP' (seedMonopole_coefficientsSmooth E).2.1).2
    exact ((seedUpper_sliceU ((hGrSmooth.contDiffAt hN).differentiableAt (by simp))).const_mul 2).unique hBase
  have hGr_r : HasDerivAt (fun s => radialSliceDeriv G (u,s))
      (2 * radialSliceDeriv U (u,r) + r * radialSliceDeriv (radialSliceDeriv U) (u,r)) r := by
    have h0 := seedUpper_sliceR ((hU.contDiffAt hn).differentiableAt (by simp))
    have h1 := seedUpper_sliceR ((hUr.contDiffAt hn).differentiableAt (by simp))
    have he : (fun s => radialSliceDeriv G (u,s)) =ᶠ[𝓝 r] fun s => U (u,s) + s * radialSliceDeriv U (u,s) :=
      hrNear.mono fun s hs => hGr (u,s) hs
    apply ((h0.add ((hasDerivAt_id' r).fun_mul h1)).congr_of_eventuallyEq he).congr_deriv
    ring
  have hDr : HasDerivAt (fun s => D (u,s)) ((K (u,r) - D (u,r)) / r) r := by
    apply ((E.fields.radialEinstein (u,r) ha hr).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv
    dsimp only [D,monopoleD]
    field_simp [hr.ne']
    ring
  have hDGr := (hDr.mul hGr_r).deriv
  have hTemp := E.temporalConstraint hχ hz ha hr
  have hVeq : angularSliceDeriv V (u,r) = S (u,r) * V (u,r) +
      c.gamma/2 * G (u,r) * (G (u,r) - V (u,r) * F (u,r)) :=
    (sub_eq_iff_eq_add.mp hTemp).trans (add_comm _ _)
  have hKr : angularSliceDeriv K (u,r) = S (u,r) * K (u,r) := by
    exact (div_mul_cancel₀ _ (E.fields.k_pos (u,r) ha).ne').symm
  have hAt := hGr (u,r) ha
  have hWave0 : 2 * radialSliceDeriv G (u,r) = K (u,r) * F (u,r) + V (u,r) * μ (u,r) := by
    rw [hAt]
    exact E.scalarWave hχ hz ha hr
  have hD' : radialSliceDeriv D (u,r) = (K (u,r) - D (u,r))/r := hDr.deriv
  have hDGr' : radialSliceDeriv (fun p => D p * radialSliceDeriv G p) (u,r) =
      (K (u,r) - D (u,r))/r * radialSliceDeriv G (u,r) + D (u,r) *
        (2 * radialSliceDeriv U (u,r) + r * radialSliceDeriv (radialSliceDeriv U) (u,r)) := hDGr
  have hKE : monopoleK E (u,r) = -radialSliceDeriv D (u,r)/r +
      c.gamma/2 * (2 * G (u,r) - V (u,r) * F (u,r)) * μ (u,r) := rfl
  have hNE : monopoleN E (u,r) = -(c.gamma/2) * μ (u,r) := rfl
  rw [hGr_u,hDGr',hVeq,hKr,hKE,hNE,hD',hWave0]
  rw [hAt]
  dsimp only [G,monopoleG,D,monopoleD]
  field_simp [hr.ne']
  ring

/-- The scalar `C₁′ = M E − B K` identity from the original monopole
reduction, with `M = g²`, `B = g`, and `E = −D₁/r`. -/
theorem SeedDiamondRawInputs.monopole_C₁_radial (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {u r : ℝ}
    (ha : (u,r) ∈ E.U ×ˢ E.S) (hr : 0 < r) :
    let g := monopoleG E
    HasDerivAt (fun s => seedMonopoleC₁ E (u,s))
      ((g (u,r))^2 * (-(monopoleD₁ E (u,r))/r) - g (u,r) * monopoleK E (u,r)) r := by
  intro g
  let D := monopoleD E
  let S := monopoleS E
  let d := monopoleD₁ E
  let μ := monopoleMu E
  let P := E.U ×ˢ (E.S ∩ Ioi (0 : ℝ))
  have hP : IsOpen P := E.open_u.prod (E.open_s.inter isOpen_Ioi)
  have hAt : (u,r) ∈ P := ⟨ha.1,ha.2,hr⟩
  have hn := hP.mem_nhds hAt
  obtain ⟨hD,hg,hS⟩ := seedMonopole_coefficientsSmooth E
  have hφ := E.fields.smooth.2.2.mono (show P ⊆ E.U ×ˢ E.S from fun _ h => ⟨h.1,h.2.1⟩)
  have hF := (seedUpper_sliceSmooth hP hφ).2
  obtain ⟨hgu,hgr⟩ := seedUpper_sliceSmooth hP hg
  have hg' := seedUpper_sliceR ((hg.contDiffAt hn).differentiableAt (by simp))
  have hd' : HasDerivAt (fun s => d (u,s)) (c.gamma/2 * radialSliceDeriv (radialSliceDeriv E.fields.φ) (u,r)) r :=
    (seedUpper_sliceR ((hF.contDiffAt hn).differentiableAt (by simp))).const_mul (c.gamma/2)
  have hgu' := seedUpper_sliceR ((hgu.contDiffAt hn).differentiableAt (by simp))
  have hDgr' := seedUpper_sliceR (((hD.mul hgr).contDiffAt hn).differentiableAt (by simp))
  have hS' := seedMonopole_logSlope E hχ hz ha hr
  have hLaw := seedMonopole_gaugeWave E hχ hz ha hr
  have hMix := seedSlice_mixed ((hg.contDiffAt hn).of_le (by simp))
  apply (((((hg'.fun_pow 2).neg.mul hd').sub (hgu'.const_mul 2)).add hDgr').add
    ((hS'.mul hg').const_mul 2)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.neg_apply]
  change (-(2 * g (u,r) * radialSliceDeriv g (u,r)) * d (u,r) +
      (-(g (u,r)^2)) * (c.gamma/2 * radialSliceDeriv (radialSliceDeriv E.fields.φ) (u,r))) -
    2 * radialSliceDeriv (angularSliceDeriv g) (u,r) +
    radialSliceDeriv (fun p => D p * radialSliceDeriv g p) (u,r) +
    2 * (d (u,r) * (radialSliceDeriv g (u,r) - g (u,r)/r) * g (u,r) +
      S (u,r) * radialSliceDeriv g (u,r)) = _
  rw [hMix,hLaw]
  dsimp only [monopoleN,monopoleMu,d,monopoleD₁]
  ring

private theorem seedMonopole_potential_eq (E : SeedDiamondRawInputs e z τ b) {a : ℝ × ℝ}
    (ha : a ∈ E.U ×ˢ E.S) (hg : monopoleG E a ≠ 0) :
    seedMonopolePotential E a = -monopoleK E a -
      2 * radialSliceDeriv (monopoleG E) a * seedMonopoleC₁ E a / (monopoleG E a)^2 := by
  have hk := (E.fields.k_pos a ha).ne'
  let g := monopoleG E
  let D := monopoleD E
  let d := monopoleD₁ E a
  let K := monopoleK E a
  let k := E.fields.k a
  let ku := angularSliceDeriv E.fields.k a
  let gu := angularSliceDeriv g a
  let gr := radialSliceDeriv g a
  change -K + 2 * gr * (d - 2 * ku/(k * g a) + 2 * gu/(g a)^2 - D a * gr/(g a)^2) =
    -K - 2 * gr * ((-(g a)^2) * d - 2 * gu + D a * gr + 2 * (ku/k * g a))/(g a)^2
  have hg0 : g a ≠ 0 := hg
  have hk0 : k ≠ 0 := hk
  field_simp [hk0,hg0]
  ring

end QG.Scalar.Laboratory
