import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

/-! Reverse the curved monopole master reduction on an open chart patch. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG monopoleD monopoleS monopoleD₁ monopoleK monopoleN
  seedMonopole_coefficientsSmooth seedMonopole_logSlope seedMonopole_gaugeWave seedMonopole_potential_eq
  from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Reverse the exact curved monopole master reduction on an open portion
of the original chart where its gauge column is nonzero. The prescribed
master and gauge primitive satisfy the unchanged master and transport
equations there. The displayed reconstruction gives the reduced scalar
equation, radial constraint and moment law of Volume III. -/
theorem SeedDiamondRawInputs.monopole_master_backSubstitution (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hSub : O ⊆ E.U ×ˢ (E.S ∩ Ioi (0 : ℝ)))
    (hNonzero : ∀ a ∈ O, monopoleG E a ≠ 0)
    {T ζ : ℝ × ℝ → ℝ} (hT : ContDiffOn ℝ ∞ T O) (hζ : ContDiffOn ℝ ∞ ζ O)
    (hPrimitive : ∀ a ∈ O, radialSliceDeriv ζ a = -2 * radialSliceDeriv T a / monopoleG E a)
    (hMaster : ∀ a ∈ O, 2 * angularSliceDeriv (radialSliceDeriv T) a =
      radialSliceDeriv (fun p => monopoleD E p * radialSliceDeriv T p) a + seedMonopolePotential E a * T a) :
    let g := monopoleG E
    let D := monopoleD E
    let H := fun p => T p + g p * ζ p
    let n := fun p => (g p)^2 * ζ p
    let l := fun p => angularSliceDeriv ζ p + monopoleS E p * ζ p +
      D p * radialSliceDeriv T p / g p + seedMonopoleC₁ E p * T p / (g p)^2
    let v := fun p => E.fields.V p * l p + c.gamma/2 *
      ((2 * g p - E.fields.V p * radialSliceDeriv E.fields.φ p) * H p - n p)
    ∀ a ∈ O,
      2 * angularSliceDeriv (radialSliceDeriv H) a =
        radialSliceDeriv (fun p => D p * radialSliceDeriv H p) a + monopoleK E a * H a +
          monopoleN E a * n a + 2 * radialSliceDeriv g a * l a ∧
      radialSliceDeriv l a = monopoleD₁ E a * (radialSliceDeriv H a - H a/a.2) ∧
      radialSliceDeriv n a = 2 * g a * radialSliceDeriv H a ∧
      radialSliceDeriv v a = E.fields.k a * l a := by
  intro g D H n l v a ha
  let S := monopoleS E
  let C := seedMonopoleC₁ E
  let d := monopoleD₁ E
  let gr := radialSliceDeriv g
  let gu := angularSliceDeriv g
  let Tr := radialSliceDeriv T
  let Tu := angularSliceDeriv Tr
  let Dr := radialSliceDeriv D
  let DTr (p : ℝ × ℝ) := D p * Tr p
  let Dgr (p : ℝ × ℝ) := D p * gr p
  let K := monopoleK E
  let N := monopoleN E
  let Z := seedMonopolePotential E
  have ha' := hSub ha
  have haChart : a ∈ E.U ×ˢ E.S := ⟨ha'.1,ha'.2.1⟩
  have hr : 0 < a.2 := ha'.2.2
  have hn := hO.mem_nhds ha
  have hg0 : g a ≠ 0 := hNonzero a ha
  obtain ⟨hD,hg,hS⟩ := seedMonopole_coefficientsSmooth E
  have hD := hD.mono hSub
  have hg := hg.mono hSub
  have hTr := (seedUpper_sliceSmooth hO hT).2
  have hgr := (seedUpper_sliceSmooth hO hg).2
  have huNear : ∀ᶠ t in 𝓝 a.1, (t,a.2) ∈ O :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hn
  have hrNear : ∀ᶠ s in 𝓝 a.2, (a.1,s) ∈ O :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hn
  have hHr (p : ℝ × ℝ) (hp : p ∈ O) : radialSliceDeriv H p = -Tr p + gr p * ζ p := by
    have hHere := hO.mem_nhds hp
    have ht := seedUpper_sliceR ((hT.contDiffAt hHere).differentiableAt (by simp))
    have hg' := seedUpper_sliceR ((hg.contDiffAt hHere).differentiableAt (by simp))
    have hz : HasDerivAt (fun s => ζ (p.1,s)) (-2 * Tr p / g p) p.2 :=
      (seedUpper_sliceR ((hζ.contDiffAt hHere).differentiableAt (by simp))).congr_deriv (hPrimitive p hp)
    have h := (ht.add (hg'.mul hz)).deriv
    change radialSliceDeriv H p = Tr p + (gr p * ζ p + g p * (-2 * Tr p / g p)) at h
    rw [h]
    have h0 : g p ≠ 0 := hNonzero p hp
    field_simp [h0]
    ring
  have hζr : HasDerivAt (fun s => ζ (a.1,s)) (-2 * Tr a / g a) a.2 :=
    (seedUpper_sliceR ((hζ.contDiffAt hn).differentiableAt (by simp))).congr_deriv (hPrimitive a ha)
  have hζu := seedUpper_sliceU ((hζ.contDiffAt hn).differentiableAt (by simp))
  have hg' : HasDerivAt (fun s => g (a.1,s)) (gr a) a.2 :=
    seedUpper_sliceR ((hg.contDiffAt hn).differentiableAt (by simp))
  have hgu := seedUpper_sliceU ((hg.contDiffAt hn).differentiableAt (by simp))
  have hTru := seedUpper_sliceU ((hTr.contDiffAt hn).differentiableAt (by simp))
  have hDTr' := seedUpper_sliceR (((hD.mul hTr).contDiffAt hn).differentiableAt (by simp))
  have hDgr' := seedUpper_sliceR (((hD.mul hgr).contDiffAt hn).differentiableAt (by simp))
  have hHru : angularSliceDeriv (radialSliceDeriv H) a =
      -Tu a + (angularSliceDeriv gr a * ζ a + gr a * angularSliceDeriv ζ a) := by
    have he := huNear.mono fun t ht => hHr (t,a.2) ht
    have hgru := seedUpper_sliceU ((hgr.contDiffAt hn).differentiableAt (by simp))
    exact ((hTru.neg.add (hgru.mul hζu)).congr_of_eventuallyEq he).deriv
  have hDHr : radialSliceDeriv (fun p => D p * radialSliceDeriv H p) a =
      -radialSliceDeriv DTr a + (radialSliceDeriv Dgr a * ζ a + Dgr a * (-2 * Tr a / g a)) := by
    have he : (fun s => D (a.1,s) * radialSliceDeriv H (a.1,s)) =ᶠ[𝓝 a.2]
        fun s => -DTr (a.1,s) + Dgr (a.1,s) * ζ (a.1,s) := by
      filter_upwards [hrNear] with s hs
      rw [hHr (a.1,s) hs]
      dsimp only [DTr,Dgr]
      ring
    exact ((hDTr'.neg.add (hDgr'.mul hζr)).congr_of_eventuallyEq he).deriv
  have hMaster' : 2 * Tu a = radialSliceDeriv DTr a + Z a * T a := hMaster a ha
  have hZ : Z a = -K a - 2 * gr a * C a / (g a)^2 := seedMonopole_potential_eq E haChart hg0
  have hGauge : 2 * angularSliceDeriv gr a = radialSliceDeriv Dgr a + K a * g a +
      N a * (g a)^2 + 2 * gr a * S a := seedMonopole_gaugeWave E hχ hz haChart hr
  have hScalar : 2 * angularSliceDeriv (radialSliceDeriv H) a =
      radialSliceDeriv (fun p => D p * radialSliceDeriv H p) a + K a * H a + N a * n a + 2 * gr a * l a := by
    calc
      2 * angularSliceDeriv (radialSliceDeriv H) a =
          -(2 * Tu a) + (2 * angularSliceDeriv gr a) * ζ a + 2 * gr a * angularSliceDeriv ζ a := by
        rw [hHru]
        ring
      _ = _ := by
        rw [hMaster',hGauge,hZ,hDHr]
        dsimp only [H,n,l,Dgr, ← show S = monopoleS E from rfl, ← show C = seedMonopoleC₁ E from rfl,
          ← show Tr = radialSliceDeriv T from rfl]
        field_simp [hg0]
        ring
  have hL : HasDerivAt (fun s => l (a.1,s)) (d a * (radialSliceDeriv H a - H a/a.2)) a.2 := by
    have hζur : HasDerivAt (fun s => angularSliceDeriv ζ (a.1,s))
        ((-(radialSliceDeriv DTr a + Z a * T a) * g a - (-2 * Tr a) * gu a)/(g a)^2) a.2 := by
      have he := huNear.mono fun t ht => hPrimitive (t,a.2) ht
      have h0 := (((hTru.const_mul (-2)).div hgu hg0).congr_of_eventuallyEq he).deriv
      have h := seedUpper_sliceR (((seedUpper_sliceSmooth hO hζ).1.contDiffAt hn).differentiableAt (by simp))
      apply h.congr_deriv
      rw [seedSlice_mixed ((hζ.contDiffAt hn).of_le (by simp))]
      change deriv (fun x => radialSliceDeriv ζ (x,a.2)) a.1 = _
      rw [h0]
      change ((-2 * Tu a) * g a - (-2 * Tr a) * gu a)/(g a)^2 = _
      rw [show -2 * Tu a = -(2 * Tu a) by ring,hMaster']
    have hSr := seedMonopole_logSlope E hχ hz haChart hr
    have hCr := E.monopole_C₁_radial hχ hz haChart hr
    have hTr' := seedUpper_sliceR ((hTr.contDiffAt hn).differentiableAt (by simp))
    have hT' := seedUpper_sliceR ((hT.contDiffAt hn).differentiableAt (by simp))
    have hD' := seedUpper_sliceR ((hD.contDiffAt hn).differentiableAt (by simp))
    have hDTrAt : radialSliceDeriv DTr a = Dr a * Tr a + D a * radialSliceDeriv Tr a :=
      (hD'.mul hTr').deriv
    have hAlg : C a = -(g a)^2*d a - 2*gu a + D a*gr a + 2*(S a*g a) := rfl
    apply ((((hζur.add (hSr.mul hζr)).add ((hD'.mul hTr').div hg' hg0)).add
      ((hCr.mul hT').div (hg'.pow 2) (pow_ne_zero 2 hg0)))).congr_deriv
    rw [hHr a ha,hZ,hDTrAt]
    change _ = d a * (-Tr a + gr a * ζ a - (T a + g a * ζ a)/a.2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.mul_apply]
    change ((-(Dr a*Tr a + D a*radialSliceDeriv Tr a + (-K a - 2*gr a*C a/(g a)^2)*T a)*g a -
      (-2*Tr a)*gu a)/(g a)^2 + (d a*(gr a-g a/a.2)*ζ a + S a*(-2*Tr a/g a))) +
      ((Dr a*Tr a+D a*radialSliceDeriv Tr a)*g a-(D a*Tr a)*gr a)/(g a)^2 +
      (((((g a)^2*(-d a/a.2) - g a*K a)*T a + C a*Tr a)*(g a)^2 -
      (C a*T a)*(2*g a*gr a))/((g a)^2)^2) = _
    rw [hAlg]
    field_simp [hg0,hr.ne']
    ring
  have hN : HasDerivAt (fun s => n (a.1,s)) (2 * g a * radialSliceDeriv H a) a.2 := by
    apply ((hg'.pow 2).mul hζr).congr_deriv
    rw [hHr a ha]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    field_simp [hg0]
    ring
  refine ⟨hScalar,hL.deriv,hN.deriv,?_⟩
  let V := E.fields.V
  let F := radialSliceDeriv E.fields.φ
  let P₀ p := 2 * g p - V p * F p
  have hF := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2).2
  have hF' := seedUpper_sliceR ((hF.contDiffAt ((E.open_u.prod E.open_s).mem_nhds haChart)).differentiableAt (by simp))
  have hV' := E.fields.radialEinstein a haChart hr
  have hH := seedUpper_sliceR (((hT.add (hg.mul hζ)).contDiffAt hn).differentiableAt (by simp))
  have hWave : 2 * gr a = E.fields.k a * F a + V a * (radialSliceDeriv F a + F a/a.2) := by
    have hU := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2).1
    have hU' := seedUpper_sliceR ((hU.contDiffAt ((E.open_u.prod E.open_s).mem_nhds haChart)).differentiableAt (by simp))
    have hGr := ((hasDerivAt_id' a.2).fun_mul hU').deriv
    change gr a = _ at hGr
    rw [hGr,one_mul]
    exact E.scalarWave hχ hz haChart hr
  have hP' : HasDerivAt (fun s => P₀ (a.1,s)) (V a * F a/a.2) a.2 := by
    apply ((hg'.const_mul 2).sub (hV'.mul hF')).congr_deriv
    change 2 * gr a - (E.fields.k a * F a + V a * radialSliceDeriv F a) = _
    rw [hWave]
    ring
  have hResult : HasDerivAt (fun s => v (a.1,s)) (E.fields.k a * l a) a.2 := by
    apply ((hV'.mul hL).add (((hP'.mul hH).sub hN).const_mul (c.gamma/2))).congr_deriv
    change E.fields.k a * l a + V a * (d a * (radialSliceDeriv H a - H a/a.2)) +
      c.gamma/2 * (V a * F a/a.2 * H a + P₀ a * radialSliceDeriv H a - 2 * g a * radialSliceDeriv H a) = _
    dsimp only [d,monopoleD₁,P₀]
    change _ + V a * (c.gamma/2 * F a * _) + _ = _
    ring
  exact hResult.deriv

end QG.Scalar.Laboratory
