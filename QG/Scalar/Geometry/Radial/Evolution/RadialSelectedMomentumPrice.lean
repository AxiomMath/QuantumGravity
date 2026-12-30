import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumBackground

/-! The actual stationary tangent has a uniformly controlled H⁶
longitudinal elliptic source. -/

noncomputable section
open MeasureTheory Set Matrix
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option backward.isDefEq.respectTransparency false

/-- On the original selected stationary ray the flat vector Laplacian of
the longitudinal auxiliary tangent is bounded in order-six spatial
Lebesgue Sobolev norm by the original order-six free energy norm. -/
theorem continuation_selected_momentum_source_price
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w ∧
        (∀ q : AuxiliarySlot, ∀ l : List Axis, l.length ≤ 4 → ∀ x : Space3,
          HasDerivAt (fun s : ℝ =>
            spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) ∧
        ∀ j, RadialRateJets (C * xNorm 6 w) (vectorLap (nativeAuxiliaryIncrement v).1.2 j) := by
  obtain ⟨V,hV,hEq⟩ := continuation_selected_momentum_equation A hK
  obtain ⟨B,hB,hBG⟩ := continuation_radial_momentum_background A hK
  obtain ⟨G,hG,hVP⟩ := continuation_selected_variation_prices A hK hV
  let D := 64 * (B * (64 * (B * G)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let T := max G D
  have hT : 0 ≤ T := hG.trans (le_max_left _ _)
  let L := 132 * 64 ^ 2 * B ^ 2 * T
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨V + L, add_nonneg hV hL, fun t ht w hw => ?_⟩
  let N := xNorm 6 w
  have hN : 0 ≤ N := xNorm_nonneg _ _
  obtain ⟨v,hv,hJet,hIdent⟩ := hEq t ht w hw
  have hVal (q : AuxiliarySlot) (x : Space3) :=
    hJet q [] (by simp) x
  obtain ⟨hMetric,hMetricRate,hMom,hp,hφ⟩ := hVP t ht w hw v hv hVal
  obtain ⟨hInv,hb,hbV,hBik,hDik,hPik,hpB,hφB⟩ := hBG t ht
  let z := Energy.data (A.y t)
  let p := Energy.potentials (A.a t)
  let H := z.metric units p
  let B₀ : Metric3 := fun x => (H x)⁻¹
  let dH := radialMetricVariationJet units w v []
  let dB : Metric3 := fun x => -(B₀ x * dH x * B₀ x)
  let b (x : Space3) := (1 + (A.a t).1.1 x)⁻¹
  have hdB (i j : Axis) : RadialValueJets (D * N) (fun x => dB x i j) := by
    have he : (fun x => dB x i j) = (-1 : ℝ) • (fun x => b x * (b x * dH x i j)) := by
      funext x
      change (-(B₀ x * dH x * B₀ x)) i j = _
      have hh : B₀ x = b x • (1 : Mat3) := hInv x
      rw [hh]
      simp only [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one,
        Matrix.neg_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [he]
    have h₁ := radial_coefficient_mul_homogeneous hB (mul_nonneg hG hN) hb hbV (hMetric i j)
    have h₂ := radial_coefficient_mul_homogeneous hB (by positivity) hb hbV h₁
    refine (h₂.scale (-1)).mono ?_
    dsimp only [D,N]
    simp only [norm_neg, norm_one, one_mul]
    ring_nf
    exact le_rfl
  have hGT : G * N ≤ T * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  have hDT : D * N ≤ T * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hN
  refine ⟨v, hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hN), hJet, fun j => ?_⟩
  have hS := radial_momentum_source_price hB (mul_nonneg hT hN) hBik
    (fun k i j => (hDik k i j).1) (fun k i j => (hDik k i j).2) hPik hpB
    (fun k => (hφB k).1) (fun k => (hφB k).2) (fun i j => (hdB i j).mono hDT)
    (fun k i j => (hMetricRate k i j).mono hGT) (fun i j => (hMom i j).mono hGT)
    (hp.mono hGT) (fun k => (hφ k).mono hGT) j
  have hId := funext fun x => hIdent x j
  rw [hId]
  refine hS.mono ?_
  change 132 * 64 ^ 2 * B ^ 2 * (T * N) ≤ (V + L) * N
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hV) hN

end QG.Scalar.Geometry.Dirichlet
