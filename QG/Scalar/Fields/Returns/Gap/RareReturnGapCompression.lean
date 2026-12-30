import QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

/-! The physical mixed splitting block and its laboratory energy transfers. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth rareSplitGap_continuous
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private gapWidth_pos gapShell_measurable gapShell_kernel_bound gapShellEnvelope
  gapShellConstant from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private ballMajorant ballMajorant_mem ballMajorant_sq
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

/-- The mixed upward coefficient, including the opening phase, with an
incident scalar of unit coefficient at its prescribed momentum. -/
def rareReturn_gapMixedCoefficient (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (z : SplitPlane) : ℂ :=
  rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) (fun _ _ => 1) z i j

private theorem gapMixedCoefficient_measurable (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (i j : Axis) :
    Measurable (rareReturn_gapMixedCoefficient c cut D n i j) := by
  have hQ := tt_component_measurable i j
  have hPref : Measurable (fun z : SplitPlane => rarePairPrefactor c z i j) := by
    unfold rarePairPrefactor
    dsimp only
    fun_prop
  have hS : Measurable (fun z : SplitPlane =>
      ((‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ : ℝ) : ℂ)) :=
    ((measurable_fst.norm.add measurable_snd.norm).add
      (measurable_fst.add measurable_snd).norm).complex_ofReal
  have hone : Measurable (fun _ : SplitPlane => (1 : ℂ)) := measurable_const
  have hrecip := (hone.div rareSplitGap_continuous.measurable.complex_ofReal).sub (hone.div hS)
  have h := hPref.mul ((gapShell_measurable cut D n).complex_ofReal.mul hrecip)
  change Measurable (fun z : SplitPlane => rarePairPrefactor c z i j *
    ((rareReturn_gapShell cut D n z : ℂ) *
      ((1 / (rareSplitGap z : ℂ)) - (1 / ((‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ : ℝ) : ℂ))))) at h
  convert h using 1
  funext z
  simp only [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, zero_add, mul_one, rareSplitGap]

private theorem gapMixedCoefficient_bound (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (z : SplitPlane) :
    ‖rareReturn_gapMixedCoefficient c cut D n i j z‖ ≤
      ballMajorant (gapShellEnvelope c (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)))
        (cutDyad D.first n)⁻¹ z.1 := by
  simpa only [rareReturn_gapMixedCoefficient, norm_one, mul_one] using
    gapShell_kernel_bound c cut D n (fun _ _ => 1) z i j

/-- The actual mixed scalar-to-tensor–scalar shell block on ordered waves
with arbitrary common spectators. Spin symmetrization supplies the Wick
occupation coefficient on the physical sectors. -/
def rareReturn_gapMixedBlock {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (i j : Axis) :
    Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν) := by
  let t := cutDyad D.first n
  let w := gapStageWidth D t
  refine rareReturn_splitBlock ν ((gapMixedCoefficient_measurable c cut D n i j).comp measurable_fst)
    (ballMajorant_mem (gapShellEnvelope c t w) t⁻¹) (fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (gapMixedCoefficient_bound c cut D n i j z.1).trans (le_abs_self _)

theorem rareReturn_gapMixedBlock_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (i j : Axis)
    (f : Lp ℂ 2 (incidentMeasure ν)) : rareReturn_gapMixedBlock ν c cut D n i j f =ᵐ[splitMeasure ν]
      fun z => rareReturn_gapMixedCoefficient c cut D n i j z.1 * f (z.1.1 + z.1.2, z.2) := by
  unfold rareReturn_gapMixedBlock
  exact rareReturn_splitBlock_ae ν _ _ _ f

/-- The mixed upward block and its Hilbert adjoint have the same uniform
physical price on each shell, including when a second particle is a spectator. -/
theorem rareReturn_gapMixedBlock_norm (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
      (cut : ShearCut) (D : RareGapCut) (n : ℕ) (i j : Axis),
      let t := cutDyad D.first n
      let w := gapStageWidth D t
      let B := rareReturn_gapMixedBlock ν c cut D n i j
      ‖B‖ ^ 2 ≤ C * w ^ 5 / t ^ 2 ∧ ‖B.adjoint‖ ^ 2 ≤ C * w ^ 5 / t ^ 2 := by
  let C := (4 * Real.pi / 3) * (2 * gapShellConstant c)^2 * 4^5
  refine ⟨C, by positivity, ?_⟩
  intro Y _ ν _ cut D n i j t w B
  have ht : 0 < t := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos _ _
  let a := (4 * t * w)⁻¹
  let M := ballMajorant (gapShellEnvelope c t w) t⁻¹
  have hB : ‖B‖ ≤ Real.sqrt (∫ k, ‖M k‖ ^ 2) := by
    dsimp only [B, M, rareReturn_gapMixedBlock]
    exact rareReturn_splitBlock_norm ν _ _ _
  have hm : 0 ≤ ∫ k, ‖M k‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hmass : (∫ k, ‖M k‖ ^ 2) = C * w ^ 5 / t ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [ballMajorant_sq _ (inv_nonneg.mpr ht.le)]
    change (2 * gapShellConstant c * t⁻¹ ^ 2 / (Real.sqrt (a^3) * a))^2 *
      ((4 * Real.pi / 3) * t⁻¹ ^ 3) = _
    rw [div_pow, mul_pow (Real.sqrt (a^3)), Real.sq_sqrt (by dsimp [a]; positivity)]
    dsimp only [a, C]
    field_simp [ht.ne', hw.ne']
  have hsq := pow_le_pow_left₀ (norm_nonneg B) hB 2
  rw [Real.sq_sqrt hm, hmass] at hsq
  have hadj : ‖B.adjoint‖ = ‖B‖ := LinearIsometryEquiv.norm_map _ _
  exact ⟨hsq, by rw [hadj]; exact hsq⟩

private def gapTransfer (c : Constants) (z : SplitPlane) : ℝ :=
  c.hbar * rareSplitGap z

private def gapSquareTransfer (c : Constants) (z : SplitPlane) : ℝ :=
  (c.hbar * ‖z.1‖)^2 + (c.hbar * ‖z.2‖)^2 - (c.hbar * ‖z.1 + z.2‖)^2

/-- Both diagonal spectral transfers of a contributing shell are of its
physical shell order. Any common spectator energy cancels in the transfer. -/
theorem rareReturn_gapShell_transfer (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : SplitPlane) (hz : rareReturn_gapShell cut D n z ≠ 0) :
    let t := cutDyad D.first n
    |gapTransfer c z| ≤ 2 * c.hbar / t ∧
      |gapSquareTransfer c z| ≤ 2 * c.hbar^2 / t^2 := by
  intro t
  obtain ⟨_, hw, hlegs, hgap⟩ := rareReturn_gapShell_support cut D n z hz
  have ht : 0 < t := cutDyad_pos _ _
  have hc := c.quantum
  have hthird : ‖z.1 + z.2‖ ≤ t⁻¹ := by
    have he : planeTriple z 2 = -(z.1 + z.2) := by change -z.1 - z.2 = _; abel
    simpa only [he, norm_neg] using (hlegs 2).2.le
  have hone : ‖z.1‖ ≤ t⁻¹ := (hlegs 0).2.le
  have htwo : ‖z.2‖ ≤ t⁻¹ := (hlegs 1).2.le
  have hδ : 0 ≤ rareSplitGap z := by
    exact (by positivity : 0 ≤ (4*t*gapStageWidth D t)⁻¹).trans hgap.le
  constructor
  · rw [gapTransfer, abs_of_nonneg (mul_nonneg hc.le hδ)]
    change c.hbar * (‖z.1‖ + ‖z.2‖ - ‖z.1+z.2‖) ≤ _
    rw [div_eq_mul_inv]
    nlinarith [norm_nonneg (z.1+z.2)]
  · rw [gapSquareTransfer, abs_le, div_eq_mul_inv, ← inv_pow]
    have hq (k : Space3) (hk : ‖k‖ ≤ t⁻¹) : (c.hbar * ‖k‖)^2 ≤ (c.hbar * t⁻¹)^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk hc.le) 2
    constructor <;> nlinarith [hq _ hone, hq _ htwo, hq _ hthird,
      sq_nonneg (c.hbar * ‖z.1‖), sq_nonneg (c.hbar * ‖z.2‖),
      sq_nonneg (c.hbar * ‖z.1+z.2‖), sq_nonneg (c.hbar * t⁻¹)]

/-- The two spectral smoothings leave the mixed upward coefficient unchanged. The
hypotheses are the flat part of the Fourier profiles and the physical widths of the two
diagonal conjugations. -/
theorem rareReturn_gapMixed_timeAverages (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (z : SplitPlane) (ψE ψSquare : ℝ → ℂ)
    (hψE : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψE s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (hψSquare : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψSquare s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (eWidth sWidth : ℝ) (he : 0 < eWidth) (hs : 0 < sWidth)
    (heWidth : 2 * c.hbar / cutDyad D.first n ≤ eWidth)
    (hsWidth : 2 * c.hbar^2 / (cutDyad D.first n)^2 ≤ sWidth) :
    (∫ v : ℝ, (ψE v * Complex.exp ((v * (gapTransfer c z / eWidth) : ℝ) * Complex.I)) *
      (∫ u : ℝ, (ψSquare u * Complex.exp ((u * (gapSquareTransfer c z / sWidth) : ℝ) * Complex.I)) *
        rareReturn_gapMixedCoefficient c cut D n i j z)) =
      rareReturn_gapMixedCoefficient c cut D n i j z := by
  by_cases hz : rareReturn_gapShell cut D n z = 0
  · have hzero : rareReturn_gapMixedCoefficient c cut D n i j z = 0 := by
      simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, hz]
    simp [hzero]
  · obtain ⟨hE, hSquare⟩ := rareReturn_gapShell_transfer c cut D n z hz
    have he' : |gapTransfer c z / eWidth| ≤ 1 := by
      rw [abs_div, abs_of_pos he, div_le_iff₀ he, one_mul]
      exact hE.trans heWidth
    have hs' : |gapSquareTransfer c z / sWidth| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
      exact hSquare.trans hsWidth
    rw [integral_mul_const, integral_mul_const, hψE _ he', hψSquare _ hs', one_mul, one_mul]

end QG.Scalar.Fields
