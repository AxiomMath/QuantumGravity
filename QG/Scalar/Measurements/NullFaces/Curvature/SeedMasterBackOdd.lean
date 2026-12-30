import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackOddBalance
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedPrimitive

/-! Local reconstruction of the physical odd rows from the normalized master. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterOdd_mixed_Q seedMasterOdd_radial_congr seedMasterOdd_angular_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddWave

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x₀ : Realized c} {e : QG.Canonical.Background x₀}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A smooth odd master on a neighborhood of a positive-radius tilted
graph point is realized by the primitive anchored to that graph and its
reconstructed shift. Both fields preserve vanishing germs. -/
theorem SeedDiamondRawInputs.seedMaster_backOdd
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a scale s R r : ℝ} (ha : 2 < a) (hscale : scale ≠ 0) (hs : 0 < s)
    (T : QuotientPoint → ℝ) (hT : ContDiff ℝ ∞ T) :
    let D := P.realize hχ hz
    let p₀ : QuotientPoint := (s * (R-r),r)
    let d := monopoleD P
    let Q (p : QuotientPoint) := p.2 * T p / scale
    let F (p : QuotientPoint) := radialSliceDeriv Q p / ((a-2)*p.2^2)
    let x := seedMasterTiltedPrimitive s R F
    let U (p : QuotientPoint) := (d p * radialSliceDeriv Q p - angularSliceDeriv Q p) /
      ((a-2)*p.2^2) - angularSliceDeriv x p
    p₀ ∈ D.patch →
    (∀ᶠ p in 𝓝 p₀, 2 * radialSliceDeriv (angularSliceDeriv T) p =
      radialSliceDeriv (fun q => d q * radialSliceDeriv T q) p -
        (a * D.k p - 3 * (D.k p - d p)) * T p / p.2^2) →
    (∃ V : Set QuotientPoint, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ D.patch ∧
      ContDiffOn ℝ ∞ x V ∧ ContDiffOn ℝ ∞ U V ∧
      ∀ p ∈ V, seedMasterOddQ D U p = Q p ∧ scale * seedMasterOddQ D U p / p.2 = T p ∧
        seedMasterOddDefect D a x U p = 0 ∧
        radialSliceDeriv (seedMasterOddQ D U) p = (a-2)*p.2^2*radialSliceDeriv x p ∧
        2*p.2*radialSliceDeriv (angularSliceDeriv (fun q => q.2*x q)) p =
          radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv x q) p -
            radialSliceDeriv (fun q => q.2^2 * U q) p) ∧
    (T =ᶠ[𝓝 p₀] 0 → x =ᶠ[𝓝 p₀] 0 ∧ U =ᶠ[𝓝 p₀] 0) := by
  intro D p₀ d Q F x U hp₀ hWave
  have hA : a-2 ≠ 0 := (sub_pos.mpr ha).ne'
  have hOpen : IsOpen D.patch := D.chart.1
  have hRad (p : QuotientPoint) (hp : p ∈ D.patch) : p.2 ≠ 0 := (D.chart.2.2.2 p hp).2.1.ne'
  have hDenom (p : QuotientPoint) (hp : p ∈ D.patch) : (a-2)*p.2^2 ≠ 0 :=
    mul_ne_zero hA (pow_ne_zero 2 (hRad p hp))
  have hQ : ContDiff ℝ ∞ Q := (contDiff_snd.mul hT).div_const scale
  have hQS := seedUpper_sliceSmooth hOpen hQ.contDiffOn
  have hDen : ContDiffOn ℝ ∞ (fun p : QuotientPoint => (a-2)*p.2^2) D.patch :=
    contDiffOn_const.mul (contDiffOn_snd.pow 2)
  have hF : ContDiffOn ℝ ∞ F D.patch := hQS.2.div hDen hDenom
  obtain ⟨W,hW,hW₀,hWsub,hx,hxR⟩ := seedMasterTiltedPrimitive_local hs hOpen hp₀ hF
  constructor
  · let Good : Set QuotientPoint := {p |
        2 * radialSliceDeriv (angularSliceDeriv T) p =
          radialSliceDeriv (fun q => d q * radialSliceDeriv T q) p -
            (a * D.k p - 3 * (D.k p - d p)) * T p / p.2^2}
    obtain ⟨O,hOgood,hO,hO₀⟩ := mem_nhds_iff.mp (show Good ∈ 𝓝 p₀ from hWave)
    let V := W ∩ O
    have hV : IsOpen V := hW.inter hO
    have hSub : V ⊆ D.patch := fun q hq => hWsub hq.1
    have hxV := hx.mono (show V ⊆ W from inter_subset_left)
    have hVsmooth : ContDiffOn ℝ ∞ D.V D.patch := P.fields.smooth.2.1.mono
      (fun _ hp => ⟨hp.1,hp.2.1⟩)
    have hd : ContDiffOn ℝ ∞ d D.patch := hVsmooth.div contDiffOn_snd hRad
    have hxS := seedUpper_sliceSmooth hV hxV
    have hU : ContDiffOn ℝ ∞ U V := by
      have hNum := ((hd.mul hQS.2).sub hQS.1).mono hSub
      exact (hNum.div (hDen.mono hSub) (fun p hp => hDenom p (hSub hp))).sub hxS.1
    have hRadial (p : QuotientPoint) (hp : p ∈ V) :
        radialSliceDeriv Q p = (a-2)*p.2^2*radialSliceDeriv x p := by
      rw [hxR p hp.1]
      change radialSliceDeriv Q p = (a-2)*p.2^2*(radialSliceDeriv Q p / ((a-2)*p.2^2))
      field_simp [hA, hRad p (hSub hp)]
    have hMix (p : QuotientPoint) (hp : p ∈ V) :
        radialSliceDeriv (angularSliceDeriv Q) p =
          (a-2)*p.2^2*radialSliceDeriv (angularSliceDeriv x) p :=
      seedMasterOdd_mixed_Q a (hQ.contDiffAt.of_le (by simp))
        ((hxV.contDiffAt (hV.mem_nhds hp)).of_le (by simp))
        ((show ∀ᶠ q in 𝓝 p, q ∈ V from hV.mem_nhds hp).mono hRadial)
    have hUr (p : QuotientPoint) (hp : p ∈ V) :
        radialSliceDeriv U p = D.k p * Q p / p.2^4 := by
      have hpD := hSub hp
      have hrp := hRad p hpD
      have hD₁ : ContDiffAt ℝ 1 d p := (hd.contDiffAt (hOpen.mem_nhds hpD)).of_le (by simp)
      have hV' : HasDerivAt (fun r => D.V (p.1,r)) (D.k p) p.2 :=
        P.fields.radialEinstein p ⟨hpD.1,hpD.2.1⟩ hpD.2.2
      have hDr : radialSliceDeriv d p = (D.k p - d p) / p.2 := by
        change deriv (fun r => D.V (p.1,r) / r) p.2 = (D.k p - D.V p / p.2) / p.2
        rw [(hV'.fun_div (hasDerivAt_id' p.2) hrp).deriv]
        field_simp [hrp]
      have hB := seedMasterBackOdd_balance (d := d) a (D.k p) scale hrp hscale hT hD₁
        hDr (hOgood hp.2)
      change 2 * radialSliceDeriv (angularSliceDeriv Q) p -
        2 * angularSliceDeriv Q p / p.2 -
        radialSliceDeriv (fun q => d q * radialSliceDeriv Q q) p +
        2 * d p * radialSliceDeriv Q p / p.2 +
          (a-2) * D.k p * Q p / p.2^2 = 0 at hB
      have hQr := ((hQS.2.contDiffAt (hOpen.mem_nhds hpD)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one
      have hQu := ((hQS.1.contDiffAt (hOpen.mem_nhds hpD)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one
      have hxu : DifferentiableAt ℝ (angularSliceDeriv x) p :=
        ((hxS.1.contDiffAt (hV.mem_nhds hp)).of_le
          (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one
      have hNumer := (seedUpper_sliceR (f := fun q => d q * radialSliceDeriv Q q)
        (hD₁.differentiableAt_one.mul hQr)).fun_sub
        (seedUpper_sliceR hQu)
      have hDenom' : HasDerivAt (fun r : ℝ => (a-2)*r^2) ((a-2)*(2*p.2)) p.2 := by
        simpa using ((hasDerivAt_id' p.2).fun_pow 2).const_mul (a-2)
      have hU' : radialSliceDeriv U p =
          ((radialSliceDeriv (fun q => d q * radialSliceDeriv Q q) p -
              radialSliceDeriv (angularSliceDeriv Q) p) * ((a-2)*p.2^2) -
            (d p * radialSliceDeriv Q p - angularSliceDeriv Q p) * ((a-2)*(2*p.2))) /
              ((a-2)*p.2^2)^2 - radialSliceDeriv (angularSliceDeriv x) p :=
        ((hNumer.fun_div hDenom' (hDenom p hpD)).fun_sub (seedUpper_sliceR hxu)).deriv
      rw [hU']
      linear_combination (norm := (field_simp [hA, hrp]; ring))
        (-(1 / ((a-2)*p.2^2))) * hB + (1 / ((a-2)*p.2^2)) * hMix p hp
    have hQeq (p : QuotientPoint) (hp : p ∈ V) : seedMasterOddQ D U p = Q p := by
      unfold seedMasterOddQ
      rw [hUr p hp]
      field_simp [hRad p (hSub hp), (D.chart.2.2.2 p (hSub hp)).1.ne']
    refine ⟨V,hV,⟨hW₀,hO₀⟩,hSub,hxV,hU,?_⟩
    intro p hp
    have hpD := hSub hp
    have hrp := hRad p hpD
    have hEqGerm : seedMasterOddQ D U =ᶠ[𝓝 p] Q :=
      (show ∀ᶠ q in 𝓝 p, q ∈ V from hV.mem_nhds hp).mono hQeq
    have hVel (q : QuotientPoint) (hq : q ∈ V) : D.V q = q.2 * d q := by
      change D.V q = q.2*(D.V q/q.2)
      field_simp [hRad q (hSub hq)]
    refine ⟨hQeq p hp, ?_, ?_, ?_, ?_⟩
    · rw [hQeq p hp]
      dsimp only [Q]
      field_simp [hscale,hrp]
    · rw [seedMasterOddDefect,seedMasterOdd_angular_congr hEqGerm,
        seedMasterOdd_radial_congr hEqGerm, hVel p hp]
      dsimp only [U]
      field_simp [hA,hrp]
      ring
    · rw [seedMasterOdd_radial_congr hEqGerm]
      exact hRadial p hp
    · have hxu := ((hxS.1.contDiffAt (hV.mem_nhds hp)).of_le
          (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one
      have hRX : radialSliceDeriv (angularSliceDeriv (fun q => q.2*x q)) p =
          angularSliceDeriv x p + p.2 * radialSliceDeriv (angularSliceDeriv x) p := by
        rw [show angularSliceDeriv (fun q => q.2*x q) =
          (fun q => q.2 * angularSliceDeriv x q) from funext fun q => deriv_const_mul_field q.2]
        change deriv (fun r => r * angularSliceDeriv x (p.1,r)) p.2 = _
        simpa only [one_mul] using ((hasDerivAt_id' p.2).fun_mul (seedUpper_sliceR hxu)).deriv
      let L (q : QuotientPoint) := q.2 * D.V q * radialSliceDeriv x q
      let M (q : QuotientPoint) := q.2^2 * U q
      have hFluxEq : (fun q => L q - M q) =ᶠ[𝓝 p] fun q =>
          angularSliceDeriv Q q / (a-2) + q.2^2 * angularSliceDeriv x q := by
        filter_upwards [hV.mem_nhds hp] with q hq
        dsimp only [L,M]
        rw [hVel q hq,hxR q hq.1]
        dsimp only [F,U]
        field_simp [hA,hRad q (hSub hq)]
        ring
      have hL : ContDiffOn ℝ ∞ L V :=
        (contDiffOn_snd.mul (hVsmooth.mono hSub)).mul hxS.2
      have hM : ContDiffOn ℝ ∞ M V := (contDiffOn_snd.pow 2).mul hU
      have hL' := seedUpper_sliceR (((hL.contDiffAt (hV.mem_nhds hp)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one)
      have hM' := seedUpper_sliceR (((hM.contDiffAt (hV.mem_nhds hp)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one)
      have hQu := ((hQS.1.contDiffAt (hOpen.mem_nhds hpD)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_one
      have hR := ((seedUpper_sliceR hQu).div_const (a-2)).fun_add
        (((hasDerivAt_id' p.2).fun_pow 2).fun_mul (seedUpper_sliceR hxu))
      have hDiff : radialSliceDeriv (fun q => L q - M q) p =
          radialSliceDeriv L p - radialSliceDeriv M p := (hL'.fun_sub hM').deriv
      have hR' : radialSliceDeriv (fun q => angularSliceDeriv Q q / (a-2) +
          q.2^2 * angularSliceDeriv x q) p =
          radialSliceDeriv (angularSliceDeriv Q) p / (a-2) +
            (2*p.2*angularSliceDeriv x p + p.2^2*radialSliceDeriv (angularSliceDeriv x) p) := by
        change deriv (fun r => angularSliceDeriv Q (p.1,r) / (a-2) +
          r^2 * angularSliceDeriv x (p.1,r)) p.2 = _
        simpa using hR.deriv
      change 2*p.2*radialSliceDeriv (angularSliceDeriv (fun q => q.2*x q)) p =
        radialSliceDeriv L p - radialSliceDeriv M p
      rw [hRX, ← hDiff, seedMasterOdd_radial_congr hFluxEq, hR']
      linear_combination (norm := (field_simp [hA]; ring)) (-(1/(a-2))) * hMix p hp
  · intro hTZ
    have hQZ : Q =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hTZ] with p hp
      change p.2 * T p / scale = 0
      rw [show T p = 0 from hp, mul_zero, zero_div]
    have hQrZ : radialSliceDeriv Q =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hQZ.eventuallyEq_nhds] with _ hp
      rw [seedMasterOdd_radial_congr hp]
      simp [radialSliceDeriv]
    have hQuZ : angularSliceDeriv Q =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hQZ.eventuallyEq_nhds] with _ hp
      rw [seedMasterOdd_angular_congr hp]
      simp [angularSliceDeriv]
    have hFZ : F =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hQrZ] with p hp
      change radialSliceDeriv Q p / ((a-2)*p.2^2) = 0
      rw [show radialSliceDeriv Q p = 0 from hp, zero_div]
    have hxZ : x =ᶠ[𝓝 p₀] 0 := seedMasterTiltedPrimitive_zeroGerm hs hFZ
    have hxuZ : angularSliceDeriv x =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hxZ.eventuallyEq_nhds] with _ hp
      rw [seedMasterOdd_angular_congr hp]
      simp [angularSliceDeriv]
    refine ⟨hxZ,?_⟩
    filter_upwards [hQrZ,hQuZ,hxuZ] with p hpR hpU hpx
    change (d p * radialSliceDeriv Q p - angularSliceDeriv Q p) / ((a-2)*p.2^2) -
      angularSliceDeriv x p = 0
    simp [show radialSliceDeriv Q p = 0 from hpR, show angularSliceDeriv Q p = 0 from hpU,
      show angularSliceDeriv x p = 0 from hpx]

end QG.Scalar.Laboratory
