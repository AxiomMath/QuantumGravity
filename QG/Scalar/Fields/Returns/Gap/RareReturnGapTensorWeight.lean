import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorInsertion

/-! Spectral transfers and energy weights on the ordered tensor-daughter paths. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private tensorIncident_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorInsertion
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private gapTransfer gapSquareTransfer from QG.Scalar.Fields.Returns.Gap.RareReturnGapCompression

/-- The exact laboratory energy and squared-energy transfers are independent of the spin
row. The two spectral averages therefore fix every component of the tensor-incoming shell
block. -/
theorem rareReturn_gapVertex_timeAverages (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (V : SplitPlane → ℂ) (z : SplitPlane) (ψE ψSquare : ℝ → ℂ)
    (hψE : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψE s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (hψSquare : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψSquare s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (eWidth sWidth : ℝ) (he : 0 < eWidth) (hs : 0 < sWidth)
    (heWidth : 2 * c.hbar / cutDyad D.first n ≤ eWidth)
    (hsWidth : 2 * c.hbar^2 / (cutDyad D.first n)^2 ≤ sWidth) :
    (∫ v : ℝ, (ψE v * Complex.exp ((v * (gapTransfer c z / eWidth) : ℝ) * Complex.I)) *
      (∫ u : ℝ, (ψSquare u * Complex.exp ((u * (gapSquareTransfer c z / sWidth) : ℝ) * Complex.I)) *
        rareReturn_gapVertexCoefficient cut D n V z)) = rareReturn_gapVertexCoefficient cut D n V z := by
  by_cases hz : rareReturn_gapShell cut D n z = 0
  · simp [rareReturn_gapVertexCoefficient, hz]
  · obtain ⟨hE, hSquare⟩ := rareReturn_gapShell_transfer c cut D n z hz
    have he' : |gapTransfer c z / eWidth| ≤ 1 := by
      rw [abs_div, abs_of_pos he, div_le_iff₀ he, one_mul]
      exact hE.trans heWidth
    have hs' : |gapSquareTransfer c z / sWidth| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
      exact hSquare.trans hsWidth
    rw [integral_mul_const, integral_mul_const, hψE _ he', hψSquare _ hs', one_mul, one_mul]

/-- On the ordered output of the tensor-daughter path, all three active
momenta have comoving total energy bounded by the two dyad widths.
An arbitrary external spectator is carried unchanged. -/
theorem rareReturn_gapTensorTwoBlock_energy_window {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (i j : Axis) (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D b z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (f : Lp ℂ 2 (incidentMeasure ν))
    (hAnn : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) :
    let w := gapStageWidth D (cutDyad D.first a)
    let v := gapStageWidth D (cutDyad D.first b)
    ∀ᵐ z ∂splitMeasure (incidentMeasure ν),
      rareReturn_gapTensorTwoBlock ν c cut D a b i j V hVmeas C hC hV f z ≠ 0 →
      L * c.hbar * (‖z.1.1‖ + ‖z.1.2‖ + ‖z.2.1‖) ≤ 4 * c.hbar * R * w * (1 + 8*v) := by
  intro w v
  let t := cutDyad D.first a
  let s := cutDyad D.first b
  let Q := splitIncident_quasiPreserving (incidentMeasure ν)
  have hP := (splitIncident_quasiPreserving ν).comp
    ((tensorIncident_preserving ν).quasiMeasurePreserving.comp Q)
  have ht : 0 < t := cutDyad_pos _ _
  have hs : 0 < s := cutDyad_pos _ _
  filter_upwards [rareReturn_gapTensorTwoBlock_ae ν c cut D a b i j V hVmeas C hC hV f,
    hP.ae hAnn] with z hz hinc hOut
  let x : SplitPlane := (z.1.1 + z.1.2, z.2.1)
  let y : SplitPlane := z.1
  let q : Space3 × Y := (x.1+x.2,z.2.2)
  change _ = rareReturn_gapVertexCoefficient cut D b V y *
    (rareReturn_gapMixedCoefficient c cut D a i j x * f q) at hz
  change f q ≠ 0 → ‖q.1‖ ≤ R/L at hinc
  rw [hz] at hOut
  obtain ⟨hMy, hprod⟩ := mul_ne_zero_iff.mp hOut
  obtain ⟨hMx, hq⟩ := mul_ne_zero_iff.mp hprod
  have hx : rareReturn_gapShell cut D a x ≠ 0 := by
    intro h; exact hMx (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
  have hy : rareReturn_gapShell cut D b y ≠ 0 := by
    intro h; exact hMy (by simp [rareReturn_gapVertexCoefficient, h])
  obtain ⟨_, hw, hX, _⟩ := rareReturn_gapShell_support cut D a x hx
  obtain ⟨_, hv, hY, _⟩ := rareReturn_gapShell_support cut D b y hy
  have hshape : (4*t*w)⁻¹ < ‖q.1‖ := by
    have hh : planeTriple x 2 = -(x.1+x.2) := by change -x.1-x.2 = _; abel
    simpa only [hh, norm_neg, q] using (hX 2).1
  have hsmall := hshape.trans_le (hinc hq)
  rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hL] at hsmall
  have hm : ‖planeTriple x 0‖ = ‖planeTriple y 2‖ := by
    change ‖y.1+y.2‖ = ‖-y.1-y.2‖
    rw [show -y.1-y.2 = -(y.1+y.2) by abel, norm_neg]
  have hshare : t < 4*s*v := (rareReturn_gapShell_overlap cut D a b x y 0 2 hx hy hm).1
  have htw : L < 4*R*t*w := by nlinarith only [hsmall]
  have hsv : L < 16*R*s*w*v := by
    have h := mul_lt_mul_of_pos_left hshare (show 0 < 4*R*w by positivity)
    nlinarith only [htw, h]
  have hti : t⁻¹ ≤ 4*R*w/L := by
    rw [inv_eq_one_div, div_le_div_iff₀ ht hL]
    nlinarith only [htw]
  have hsi : s⁻¹ ≤ 16*R*w*v/L := by
    rw [inv_eq_one_div, div_le_div_iff₀ hs hL]
    nlinarith only [hsv]
  have h₀ : ‖z.1.1‖ ≤ 16*R*w*v/L := (hY 0).2.le.trans hsi
  have h₁ : ‖z.1.2‖ ≤ 16*R*w*v/L := (hY 1).2.le.trans hsi
  have h₂ : ‖z.2.1‖ ≤ 4*R*w/L := (hX 1).2.le.trans hti
  have hsum : ‖z.1.1‖ + ‖z.1.2‖ + ‖z.2.1‖ ≤ (4*R*w*(1+8*v))/L := by
    linarith [show (4*R*w*(1+8*v))/L = 16*R*w*v/L + 16*R*w*v/L + 4*R*w/L by ring]
  apply (mul_le_mul_of_nonneg_left hsum (mul_nonneg hL.le c.quantum.le)).trans_eq
  field_simp [hL.ne']

/-- Inserting the active comoving energy weight costs `(1+B)^p`.
This is the Lebesgue weighted (L^2) estimate on the ordered row, prior
to the finite spin sum and symmetric Fock projection. -/
theorem rareReturn_gapTensorTwoBlock_weighted {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [SigmaFinite ν] (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j : Axis)
    (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D b z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    {L R p : ℝ} (hL : 0 < L) (hR : 0 < R) (hp : 0 ≤ p) (f : Lp ℂ 2 (incidentMeasure ν))
    (hAnn : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) :
    let w := gapStageWidth D (cutDyad D.first a)
    let v := gapStageWidth D (cutDyad D.first b)
    let P := rareReturn_gapTensorTwoBlock ν c cut D a b i j V hVmeas C hC hV f
    let B := 4 * c.hbar * R * w * (1+8*v)
    ∃ g : Lp ℂ 2 (splitMeasure (incidentMeasure ν)),
      (g =ᵐ[splitMeasure (incidentMeasure ν)] fun z =>
        (((1 + L * c.hbar * (‖z.1.1‖ + ‖z.1.2‖ + ‖z.2.1‖)) ^ p : ℝ) : ℂ) * P z) ∧
      ‖g‖ ≤ (1+B)^p * ‖P‖ := by
  intro w v P B
  let W (z : SplitPlane × (Space3 × Y)) : ℝ := (1 + L * c.hbar * (‖z.1.1‖ + ‖z.1.2‖ + ‖z.2.1‖)) ^ p
  have hW : Measurable W := (by unfold W; fun_prop)
  let g (z : SplitPlane × (Space3 × Y)) : ℂ := (W z : ℂ) * P z
  have hg : AEStronglyMeasurable g (splitMeasure (incidentMeasure ν)) :=
    hW.complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable P)
  have hB : 0 ≤ B := by
    have hw : 0 < w := gapWidth_pos _ _
    have hv : 0 < v := gapWidth_pos _ _
    dsimp only [B]
    positivity [c.quantum]
  have hle : ∀ᵐ z ∂splitMeasure (incidentMeasure ν), ‖g z‖ ≤ (1+B)^p * ‖P z‖ := by
    filter_upwards [rareReturn_gapTensorTwoBlock_energy_window ν c cut D a b i j V
      hVmeas C hC hV hL hR f hAnn] with z hz
    by_cases h : P z = 0
    · simp [g, h]
    have hE : 0 ≤ L*c.hbar*(‖z.1.1‖ + ‖z.1.2‖ + ‖z.2.1‖) := by positivity [c.quantum]
    have hWz : 0 ≤ W z := Real.rpow_nonneg (by linarith) _
    change ‖(W z : ℂ) * P z‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hWz]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (add_le_add_right (hz h) 1) hp) (norm_nonneg _)
  let M : ℂ := ((1+B)^p : ℝ)
  have hM : ‖M‖ = (1+B)^p := by
    dsimp only [M]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hdom : ∀ᵐ z ∂splitMeasure (incidentMeasure ν), ‖g z‖ ≤ ‖(M • P) z‖ := by
    filter_upwards [hle, Lp.coeFn_smul M P] with z h hz
    rw [hz, Pi.smul_apply, smul_eq_mul]
    calc
      ‖g z‖ ≤ (1+B)^p * ‖P z‖ := h
      _ = ‖M * P z‖ := by rw [norm_mul, hM]
  have hm : MemLp g 2 (splitMeasure (incidentMeasure ν)) := (Lp.memLp (M • P)).norm.mono' hg hdom
  refine ⟨hm.toLp g, hm.coeFn_toLp, ?_⟩
  have hh : ∀ᵐ z ∂splitMeasure (incidentMeasure ν), ‖hm.toLp g z‖ ≤ ‖(M • P) z‖ := by
    filter_upwards [hm.coeFn_toLp, hdom] with z hz h
    simpa only [hz] using h
  simpa only [norm_smul, hM] using Lp.norm_le_norm_of_ae_le hh

end QG.Scalar.Fields
