import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSpatialLongitudinalSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets

/-! The ordinary derivative bound for the actual transverse source,
expressed in the spatial directional derivative used by the cutoff rows. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private meanCoefficient exists_meanCoefficient_prices from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices

set_option maxRecDepth 3500
set_option maxHeartbeats 2100000

theorem exists_envelopeLineD_reducedLongitudinalSource_le (c : Constants) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : ℝ, 0 ≤ G →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ReducedComponent) (p : Space3 × ℝ) (i : Axis)
      (z : Space3 × ℝ → ReducedComponent → ℝ) (w : Space3 × ℝ → ReducedRate → ℝ)
      (m : Space3 × ℝ → Axis → Index → ℝ) {μ L : ℝ},
      0 ≤ μ → μ ≤ 1 → 1 ≤ L → ‖z p‖ < δ →
      ‖z p‖ ≤ L * μ ^ 2 → ‖envelopeLineD z p i‖ ≤ L * μ ^ 2 →
      DifferentiableAt ℝ z p → DifferentiableAt ℝ w p → DifferentiableAt ℝ m p →
      (∀ k, |w p k| ≤ G * μ) → (∀ k, |envelopeLineD w p i k| ≤ L * μ) →
      (∀ a b, a ≠ 2 → |m p a b| ≤ L * μ) →
      (∀ a b, a ≠ 2 → |envelopeLineD m p i a b| ≤ L * μ) →
      (∀ a, a ≠ 2 → |envelopeLineD m p i a a.succ| ≤ L * μ ^ 2) →
      let R q := reducedLongitudinalSource c (z q) j (w q) (m q)
      DifferentiableAt ℝ R p ∧ |envelopeLineD R p i| ≤ C * (L ^ 2 * μ ^ 2) := by
  obtain ⟨δ₀,_,hδ₀,_,hCoeff⟩ := exists_meanCoefficient_prices c
  obtain ⟨δ₁,_,hδ₁,_,hPrice⟩ := exists_abs_deriv_reducedLongitudinalSource_le c
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun G hG => ?_⟩
  obtain ⟨C,hC,hPrice⟩ := hPrice G hG
  refine ⟨C,hC,?_⟩
  intro j p i z w m μ L hμ hμ₁ hL hSmall hZ hZd hz hw hm hW hWd hM hMd hFlat R
  have hz₀ := hSmall.trans_le (min_le_left _ _)
  have hA (a : Axis) (b : Index) :
      DifferentiableAt ℝ (fun q => reducedPrincipalPerturbation (z q) a b) p :=
    (((hCoeff (z p) hz₀ (.inl (a,b))).1.differentiableAt (by decide)) :
      DifferentiableAt ℝ (fun y => reducedPrincipalPerturbation y a b) (z p)).comp p hz
  have hB (k l : ReducedRate) :
      DifferentiableAt ℝ (fun q => reducedQuadratic c (z q) j k l) p :=
    (((hCoeff (z p) hz₀ (.inr (j,k,l))).1.differentiableAt (by decide)) :
      DifferentiableAt ℝ (fun y => reducedQuadratic c y j k l) (z p)).comp p hz
  have hwk (k : ReducedRate) : DifferentiableAt ℝ (fun q => w q k) p := differentiableAt_pi.mp hw k
  have hmab (a : Axis) (b : Index) : DifferentiableAt ℝ (fun q => m q a b) p :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hm a) b
  have hR : DifferentiableAt ℝ R p := by
    simp only [R, reducedLongitudinalSource_eq_transverseFlat_add]
    exact (((DifferentiableAt.fun_sum fun a _ => hmab a a.succ).fun_add
      (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => (hA a b).fun_mul (hmab a b))).fun_add
      (DifferentiableAt.fun_sum fun a _ => (hA 2 a.succ).fun_mul (hmab a ((2 : Axis).succ)))).fun_add
      (DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => (hB k l).fun_mul ((hwk k).fun_mul (hwk l)))
  refine ⟨hR,?_⟩
  let v : Space3 × ℝ := (axis i,0)
  let line (r : ℝ) := p + r • v
  have hline : HasDerivAt line v 0 := by
    simpa only [line, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hzero : line 0 = p := by simp [line]
  have hD {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {F : Space3 × ℝ → X} (hF : DifferentiableAt ℝ F p) :
      HasDerivAt (fun r => F (line r)) (envelopeLineD F p i) 0 := by
    have h := (hzero.symm ▸ hF).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa only [hzero, envelopeLineD, v, Function.comp_def] using h
  have hDwk k := hD (hwk k)
  have hDmab a b := hD (hmab a b)
  simp_rw [← envelopeLineD_apply hw] at hDwk
  simp_rw [← envelopeLineD_apply (differentiableAt_pi.mp hm _), ← envelopeLineD_apply hm] at hDmab
  obtain ⟨d,hd,hBound⟩ := hPrice j 0 (z ∘ line) (w ∘ line) (m ∘ line)
    (envelopeLineD z p i) (envelopeLineD w p i) (envelopeLineD m p i)
    hμ hμ₁ hL (by simpa only [Function.comp_apply, hzero] using hSmall.trans_le (min_le_right _ _))
    (by simpa only [Function.comp_apply, hzero] using hZ) hZd (hD hz) hDwk hDmab
    (by simpa only [Function.comp_apply, hzero] using hW) hWd
    (by simpa only [Function.comp_apply, hzero] using hM) hMd hFlat
  have he : envelopeLineD R p i = d := (hD hR).unique hd
  exact he ▸ hBound

end QG.Scalar.Geometry.AuxiliaryPrice
