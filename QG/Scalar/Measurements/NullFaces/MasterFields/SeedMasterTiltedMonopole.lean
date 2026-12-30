import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleBackSubstitution
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopoleReduced
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedPrimitive

/-! Local monopole reconstruction from the master field on the tilted graph. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG monopoleD monopoleS monopoleD₁ monopoleK monopoleN
  seedMonopole_coefficientsSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The graph-anchored monopole primitive reconstructs the original reduced
fields wherever the master equation holds near a positive graph point. -/
theorem seedMasterTiltedMonopole (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (L : SeedMasterLowChart P)
    {s R r : ℝ} (hs : 0 < s) {T : QuotientPoint → ℝ} (hT : ContDiff ℝ ∞ T)
    (hp : (s*(R-r),r) ∈ L.positive)
    (hMaster : ∀ᶠ p in 𝓝 (s*(R-r),r),
      2 * radialSliceDeriv (angularSliceDeriv T) p =
        radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv T q) p +
          seedMonopolePotential P p * T p) :
    let g := monopoleG P
    let D := monopoleD P
    let t := seedMasterTiltedPrimitive s R (fun q => -2 * radialSliceDeriv T q / g q)
    let H (q : QuotientPoint) := T q + g q * t q
    let n (q : QuotientPoint) := (g q)^2 * t q
    let ψ (q : QuotientPoint) := H q / q.2
    let ℓ (q : QuotientPoint) := angularSliceDeriv t q + monopoleS P q * t q +
      D q * radialSliceDeriv T q / g q + seedMonopoleC₁ P q * T q / (g q)^2
    let w (q : QuotientPoint) := P.fields.V q * ℓ q + c.gamma/2 *
      ((2 * g q - P.fields.V q * radialSliceDeriv P.fields.φ q) * H q - n q)
    ∃ O : Set QuotientPoint, IsOpen O ∧ (s*(R-r),r) ∈ O ∧ O ⊆ L.positive ∧
      ContDiffOn ℝ ∞ H O ∧ ContDiffOn ℝ ∞ n O ∧ ContDiffOn ℝ ∞ ψ O ∧
      ContDiffOn ℝ ∞ ℓ O ∧ ContDiffOn ℝ ∞ w O ∧
      (∀ p ∈ O,
        2 * angularSliceDeriv (radialSliceDeriv H) p =
          radialSliceDeriv (fun q => D q * radialSliceDeriv H q) p +
            monopoleK P p * H p + monopoleN P p * n p + 2 * radialSliceDeriv g p * ℓ p ∧
        radialSliceDeriv ℓ p = monopoleD₁ P p * (radialSliceDeriv H p - H p/p.2) ∧
        radialSliceDeriv n p = 2 * g p * radialSliceDeriv H p ∧
        radialSliceDeriv w p = P.fields.k p * ℓ p ∧
        n p = seedMasterMonopoleMomentum P ψ ℓ w p ∧
        p.2 * ψ p - g p * (n p / (g p)^2) = T p) ∧
      (T =ᶠ[𝓝 (s*(R-r),r)] 0 →
        t =ᶠ[𝓝 (s*(R-r),r)] 0 ∧ H =ᶠ[𝓝 (s*(R-r),r)] 0 ∧ n =ᶠ[𝓝 (s*(R-r),r)] 0 ∧
        ψ =ᶠ[𝓝 (s*(R-r),r)] 0 ∧ ℓ =ᶠ[𝓝 (s*(R-r),r)] 0 ∧ w =ᶠ[𝓝 (s*(R-r),r)] 0) := by
  intro g D t H n ψ ℓ w
  have hLow : IsOpen L.positive := L.open_u.prod (L.open_i.inter isOpen_Ioi)
  have hLowSub : L.positive ⊆ P.U ×ˢ (P.S ∩ Ioi (0 : ℝ)) := by
    intro q hq
    have h := L.sub ⟨hq.1,hq.2.1⟩
    exact ⟨h.1,h.2,hq.2.2⟩
  obtain ⟨G,hGMaster,hG,hpG⟩ := mem_nhds_iff.mp hMaster
  obtain ⟨hD₀,hg₀,hS₀⟩ := seedMonopole_coefficientsSmooth P
  have hTr₀ := (seedUpper_sliceSmooth hLow hT.contDiffOn).2
  let Q (q : QuotientPoint) := -2 * radialSliceDeriv T q / g q
  have hQ : ContDiffOn ℝ ∞ Q L.positive :=
    (contDiffOn_const.mul hTr₀).div (hg₀.mono hLowSub) (fun q hq => L.g_ne hq)
  obtain ⟨O,hO,hpO,hOSub,ht,hPrimitive⟩ := seedMasterTiltedPrimitive_local hs
    (hLow.inter hG) (show (s*(R-r),r) ∈ L.positive ∩ G from ⟨hp,hpG⟩)
    (hQ.mono inter_subset_left)
  have hOLow : O ⊆ L.positive := hOSub.trans inter_subset_left
  have hOChart := hOLow.trans hLowSub
  have hSigned : O ⊆ P.U ×ˢ P.S := fun q hq => ⟨(hOChart hq).1,(hOChart hq).2.1⟩
  have hgNe (q : QuotientPoint) (hq : q ∈ O) : g q ≠ 0 := L.g_ne (hOLow hq)
  have hrNe (q : QuotientPoint) (hq : q ∈ O) : q.2 ≠ 0 := (hOChart hq).2.2.ne'
  have hg : ContDiffOn ℝ ∞ g O := hg₀.mono hOChart
  have hD : ContDiffOn ℝ ∞ D O := hD₀.mono hOChart
  have hS := hS₀.mono hOChart
  have hV := P.fields.smooth.2.1.mono hSigned
  have hφr := ((seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2).2).mono hSigned
  obtain ⟨hgu,hgr⟩ := seedUpper_sliceSmooth hO hg
  have hD₁ : ContDiffOn ℝ ∞ (monopoleD₁ P) O := contDiffOn_const.mul hφr
  have hC : ContDiffOn ℝ ∞ (seedMonopoleC₁ P) O :=
    ((((hg.pow 2).neg.mul hD₁).sub (contDiffOn_const.mul hgu)).add
      (hD.mul hgr)).add (contDiffOn_const.mul (hS.mul hg))
  have hH : ContDiffOn ℝ ∞ H O := hT.contDiffOn.add (hg.mul ht)
  have hn : ContDiffOn ℝ ∞ n O := (hg.pow 2).mul ht
  have hψ : ContDiffOn ℝ ∞ ψ O := hH.div contDiffOn_snd hrNe
  have hℓ : ContDiffOn ℝ ∞ ℓ O :=
    ((((seedUpper_sliceSmooth hO ht).1.add (hS.mul ht)).add
      ((hD.mul (hTr₀.mono hOLow)).div hg hgNe)).add
      ((hC.mul hT.contDiffOn).div (hg.pow 2) (fun q hq => pow_ne_zero 2 (hgNe q hq))))
  have hw : ContDiffOn ℝ ∞ w O :=
    (hV.mul hℓ).add (contDiffOn_const.mul
      (((((contDiffOn_const.mul hg).sub (hV.mul hφr)).mul hH).sub hn)))
  have hMaster' (q : QuotientPoint) (hq : q ∈ O) :
      2 * angularSliceDeriv (radialSliceDeriv T) q =
        radialSliceDeriv (fun p => D p * radialSliceDeriv T p) q + seedMonopolePotential P q * T q := by
    rw [← seedSlice_mixed (hT.contDiffAt.of_le (by simp))]
    exact hGMaster (hOSub hq).2
  have hBack := P.monopole_master_backSubstitution hχ hz hO hOChart hgNe hT.contDiffOn ht
    hPrimitive hMaster'
  refine ⟨O,hO,hpO,hOLow,hH,hn,hψ,hℓ,hw,?_,?_⟩
  · intro q hq
    obtain ⟨hWave,hLapse,hMomentum,hClock⟩ := hBack q hq
    have hReadH : q.2 * ψ q = H q := by
      change q.2 * (H q / q.2) = H q
      rw [mul_comm,div_mul_cancel₀ _ (hrNe q hq)]
    have hReadN : n q / (g q)^2 = t q := mul_div_cancel_left₀ _ (pow_ne_zero 2 (hgNe q hq))
    refine ⟨hWave,hLapse,hMomentum,hClock,?_,?_⟩
    · rw [seedMasterMonopoleMomentum,hReadH]
      dsimp only [w]
      field_simp [(QG.Geometry.gamma_pos c).ne']
      ring
    · rw [hReadH,hReadN]
      exact add_sub_cancel_right (T q) (g q * t q)
  · intro hTZero
    have hTrZero : radialSliceDeriv T =ᶠ[𝓝 (s*(R-r),r)] 0 :=
      hTZero.eventuallyEq_nhds.mono fun q hq =>
        (seedMasterReduced_radial_congr hq).trans (deriv_const q.2 (0 : ℝ))
    have hQZero : Q =ᶠ[𝓝 (s*(R-r),r)] 0 := hTrZero.mono fun q hq => by
      change -2 * radialSliceDeriv T q / g q = 0
      rw [show radialSliceDeriv T q = 0 from hq,mul_zero,zero_div]
    have htZero : t =ᶠ[𝓝 (s*(R-r),r)] 0 := seedMasterTiltedPrimitive_zeroGerm hs hQZero
    have htuZero : angularSliceDeriv t =ᶠ[𝓝 (s*(R-r),r)] 0 :=
      htZero.eventuallyEq_nhds.mono fun q hq => by
        have hLine : Tendsto (fun u : ℝ => (u,q.2)) (𝓝 q.1) (𝓝 q) :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact ((hq.comp_tendsto hLine).deriv_eq).trans (deriv_const q.1 (0 : ℝ))
    have hAll : ∀ᶠ q in 𝓝 (s*(R-r),r), H q = 0 ∧ n q = 0 ∧ ψ q = 0 ∧ ℓ q = 0 ∧ w q = 0 := by
      filter_upwards [hTZero,hTrZero,htZero,htuZero] with q h₁ h₂ h₃ h₄
      simp [H,n,ψ,ℓ,w,show T q = 0 from h₁,show radialSliceDeriv T q = 0 from h₂,
        show t q = 0 from h₃,show angularSliceDeriv t q = 0 from h₄]
    exact ⟨htZero,hAll.mono fun _ h => h.1,hAll.mono fun _ h => h.2.1,
      hAll.mono fun _ h => h.2.2.1,hAll.mono fun _ h => h.2.2.2.1,hAll.mono fun _ h => h.2.2.2.2⟩

end QG.Scalar.Laboratory
