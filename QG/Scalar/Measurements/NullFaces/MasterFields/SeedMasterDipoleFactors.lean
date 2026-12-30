import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipoleMoments
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowProjection

/-! The two successive projections of the scalar dipole on the signed chart. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The degree-one inner and outer weights have orders two and three.
The two radial moment equations therefore give a fourth-order invariant,
a regular second orbit coordinate and a simple pole in the first. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleFactors
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) (hc : Convex ℝ I) (h0 : 0 ∈ I)
    (hSub : U ×ˢ I ⊆ P.U ×ˢ P.S)
    {W₀ : QuotientPoint → ℝ} (hW : ContDiffOn ℝ ∞ W₀ (U ×ˢ I))
    (hPoint : ∀ p ∈ U ×ˢ I,
      W₀ p ≠ 0 ∧ radialSliceDeriv P.fields.φ p ≠ 0 ∧ angularSliceDeriv P.fields.φ p ≠ 0 ∧
      (0 < p.2 → seedMasterDipolePivot P p = p.2^5 * W₀ p ∧
        (seedHighPolarM P 2 p).det = (p.2^5 * W₀ p)^2 ∧
        IsUnit (seedHighPolarM P 2 p).det))
    (H n R₀ : QuotientPoint → Duo)
    (hRows : ∀ q ∈ (P.realize hχ hz).patch, ContDiffAt ℝ 2 H q ∧ ContDiffAt ℝ 2 n q ∧
      ContDiffAt ℝ 2 R₀ q ∧ seedMasterReducedAt P 2 H n R₀ q)
    (hX : ∀ q, H q 0 = 0)
    (Z₀ : QuotientPoint → ℝ) (hZ₀ : ContDiffOn ℝ ∞ Z₀ (U ×ˢ I))
    (hZ : ∀ q ∈ U ×ˢ (I ∩ Ioi 0), H q 1 = q.2^2 * Z₀ q)
    (hN : ∀ u ∈ U, Tendsto (fun r => n (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ t₁ t₂ Y : QuotientPoint → ℝ,
      ContDiffOn ℝ ∞ t₁ (U ×ˢ I) ∧ ContDiffOn ℝ ∞ t₂ (U ×ˢ I) ∧
      ContDiffOn ℝ ∞ Y (U ×ˢ I) ∧
      ∀ q ∈ U ×ˢ (I ∩ Ioi 0),
        seedMasterOrbit P 2 n q = ![t₁ q / q.2,t₂ q] ∧
        seedMasterTransform P 2 H n q = ![0,q.2^4 * Y q] := by
  let S := U ×ˢ I
  let Spos := U ×ˢ (I ∩ Ioi 0)
  let B := radialSliceDeriv P.fields.φ
  let G := angularSliceDeriv P.fields.φ
  let g := monopoleG P
  let C (q : QuotientPoint) := q.2^2 * B q
  let f (q : QuotientPoint) := -seedMasterDipolePivot P q / C q
  let f₀ (q : QuotientPoint) := -W₀ q / B q
  let Z (q : QuotientPoint) := H q 1
  let X (q : QuotientPoint) := Z q - n q 0 / C q
  let Q (q : QuotientPoint) := n q 1 - (f q + g q) * (n q 0 / C q)
  let t := seedMasterOrbit P 2 n
  let T := seedMasterTransform P 2 H n
  have hS (q : QuotientPoint) (hq : q ∈ Spos) : q ∈ S := ⟨hq.1,hq.2.1⟩
  have hPatch (q : QuotientPoint) (hq : q ∈ Spos) : q ∈ (P.realize hχ hz).patch :=
    ⟨(hSub (hS q hq)).1,(hSub (hS q hq)).2,hq.2.2⟩
  obtain ⟨hG,hB⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hB₀ (q : QuotientPoint) (hq : q ∈ S) : B q ≠ 0 := (hPoint q hq).2.1
  have hf₀ : ContDiffOn ℝ ∞ f₀ S := hW.neg.div (hB.mono hSub) hB₀
  have hfn (q : QuotientPoint) (hq : q ∈ S) : f₀ q ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (hPoint q hq).1) (hB₀ q hq)
  have hf (q : QuotientPoint) (hq : q ∈ Spos) : f q = q.2^3 * f₀ q := by
    have hr : 0 < q.2 := hq.2.2
    unfold f
    rw [((hPoint q (hS q hq)).2.2.2 hr).1]
    dsimp only [C,f₀]
    field_simp [hr.ne',hB₀ q (hS q hq)]
  have hJet (q : QuotientPoint) (hq : q ∈ Spos) :
      HasDerivAt (fun r => n (q.1,r) 0) (2 * C q * radialSliceDeriv Z q) q.2 ∧
      HasDerivAt (fun r => Q (q.1,r)) (2 * f q * radialSliceDeriv X q) q.2 ∧
      t q 1 = Q q / (f q)^2 ∧ T q = ![0,X q - Q q / f q] ∧
      t q 0 = (Z q - T q 1 - g q * t q 1) / C q := by
    have hr : 0 < q.2 := hq.2.2
    have hp := hPatch q hq
    obtain ⟨hH,hn,_,hR⟩ := hRows q hp
    obtain ⟨he,_,hM⟩ := (hPoint q (hS q hq)).2.2.2 hr
    have hw : seedMasterDipolePivot P q ≠ 0 := by
      rw [he]
      exact mul_ne_zero (pow_ne_zero 5 hr.ne') (hPoint q (hS q hq)).1
    exact P.seedMaster_dipoleMoments hχ hz H n R₀ hp hH hn hR (hX q)
      (mul_ne_zero (pow_ne_zero 2 hr.ne') (hB₀ q (hS q hq))) hw hM
  obtain ⟨_,Z₃,_,hZ₃,hInner⟩ := seedMaster_lowProjection hU hI hc h0 2 (by decide)
    B Z₀ C Z (fun q => n q 0) (hB.mono hSub) hZ₀ hB₀ (fun q hq => ⟨rfl,hZ q hq⟩)
    (fun q hq => (hJet q hq).1) (fun u hu => tendsto_pi_nhds.mp (hN u hu) 0)
  have hQlim (u : ℝ) (hu : u ∈ U) : Tendsto (fun r => Q (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let A (q : QuotientPoint) :=
      (q.2^3 * f₀ q + q.2 * G q) * (q.2^2 * Z₀ q - q.2^3 * Z₃ q)
    have hA : ContDiffOn ℝ ∞ A S :=
      (((contDiffOn_snd.pow 3).mul hf₀).add (contDiffOn_snd.mul (hG.mono hSub))).mul
        (((contDiffOn_snd.pow 2).mul hZ₀).sub ((contDiffOn_snd.pow 3).mul hZ₃))
    have hAt : ContinuousAt (fun r => A (u,r)) 0 :=
      (hA.continuousOn.continuousAt ((hU.prod hI).mem_nhds ⟨hu,h0⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hAlim : Tendsto (fun r => A (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [A] using hAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hn : Tendsto (fun r => n (u,r) 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_pi_nhds.mp (hN u hu) 1
    have hEq : (fun r => n (u,r) 1 - A (u,r)) =ᶠ[𝓝[>] (0 : ℝ)] fun r => Q (u,r) := by
      filter_upwards [(hI.eventually_mem h0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with r hI' hr
      let q := (u,r)
      have hq : q ∈ Spos := ⟨hu,hI',hr⟩
      have hIn : Z q - n q 0 / C q = q.2^3 * Z₃ q := (hInner q hq).2
      have hN₁ : n q 0 / C q = q.2^2 * Z₀ q - q.2^3 * Z₃ q := by
        rw [← hIn,← hZ q hq]
        exact (sub_sub_cancel (Z q) (n q 0 / C q)).symm
      change n q 1 - A q = n q 1 - (f q + g q) * (n q 0 / C q)
      rw [hf q hq,hN₁]
      rfl
    simpa only [sub_zero] using (hn.sub hAlim).congr' hEq
  obtain ⟨L,Y,hL,hY,hOuter⟩ := seedMaster_lowProjection hU hI hc h0 3 (by decide)
    f₀ Z₃ f X Q hf₀ hZ₃ hfn (fun q hq => ⟨hf q hq,(hInner q hq).2⟩)
    (fun q hq => (hJet q hq).2.1) hQlim
  let t₂ (q : QuotientPoint) := L q / (f₀ q)^2
  let t₁ (q : QuotientPoint) := (q.2*Z₀ q - q.2^3*Y q - G q*t₂ q) / B q
  have ht₂ : ContDiffOn ℝ ∞ t₂ S :=
    hL.div (hf₀.pow 2) (fun q hq => pow_ne_zero 2 (hfn q hq))
  have ht₁ : ContDiffOn ℝ ∞ t₁ S :=
    (((contDiffOn_snd.mul hZ₀).sub ((contDiffOn_snd.pow 3).mul hY)).sub
      ((hG.mono hSub).mul ht₂)).div (hB.mono hSub) hB₀
  refine ⟨t₁,t₂,Y,ht₁,ht₂,hY,?_⟩
  intro q hq
  have hr : 0 < q.2 := hq.2.2
  obtain ⟨_,_,he₂,heT,he₁⟩ := hJet q hq
  obtain ⟨hQ,hX'⟩ := hOuter q hq
  have ht₂' : t q 1 = t₂ q := by
    rw [he₂,hQ,hf q hq]
    dsimp only [t₂]
    norm_num
    field_simp [hr.ne',hfn q (hS q hq)]
  have hT : T q = ![0,q.2^4 * Y q] := by rw [heT,hX']
  refine ⟨?_,hT⟩
  funext i
  fin_cases i
  · change t q 0 = t₁ q / q.2
    rw [he₁,hT,ht₂',show Z q = q.2^2 * Z₀ q from hZ q hq]
    change (q.2^2 * Z₀ q - q.2^4 * Y q - q.2 * G q * t₂ q) / (q.2^2 * B q) = _
    dsimp only [t₁]
    field_simp [hr.ne',hB₀ q (hS q hq)]
  · exact ht₂'

end QG.Scalar.Laboratory
