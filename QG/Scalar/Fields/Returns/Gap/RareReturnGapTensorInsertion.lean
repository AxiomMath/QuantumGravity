import QG.Scalar.Fields.Returns.Gap.RareReturnGapSecondInsertion
import QG.Scalar.Fields.Returns.Gap.RareReturnGapVertexBlock

/-! A second physical splitting on the first tensor daughter. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private SplitPlane splitMeasure incidentMeasure splitCoordinates splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

private theorem tensorIncident_preserving {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [SigmaFinite ν] :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Space3) (β := Space3) (γ := Y)).symm
      (incidentMeasure (incidentMeasure ν)) (splitMeasure ν) := by
  unfold splitMeasure
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_prodAssoc (volume : Measure Space3) volume ν).symm
    MeasurableEquiv.prodAssoc

private def tensorIncidentLp {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] :
    Lp ℂ 2 (splitMeasure ν) →ₗᵢ[ℂ] Lp ℂ 2 (incidentMeasure (incidentMeasure ν)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (tensorIncident_preserving ν)

/-- Apply a second vertex component to the tensor daughter from the first scalar-to-mixed
split. The first scalar daughter is now a spectator. -/
def rareReturn_gapTensorTwoBlock {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j : Axis)
    (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D b z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z)) :
    Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure (incidentMeasure ν)) :=
  (rareReturn_gapVertexBlock (incidentMeasure ν) cut D b V hVmeas C hC hV).comp
    ((tensorIncidentLp ν).toContinuousLinearMap.comp (rareReturn_gapMixedBlock ν c cut D a i j))

/-- The momentum matched between the two dyads is the tensor daughter's
momentum, with the original scalar daughter and all common spectators retained. -/
theorem rareReturn_gapTensorTwoBlock_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j : Axis)
    (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D b z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    (f : Lp ℂ 2 (incidentMeasure ν)) :
    rareReturn_gapTensorTwoBlock ν c cut D a b i j V hVmeas C hC hV f
      =ᵐ[splitMeasure (incidentMeasure ν)] fun z =>
        let k := z.1.1
        let p := z.1.2
        let s := z.2.1
        rareReturn_gapVertexCoefficient cut D b V (k,p) *
          (rareReturn_gapMixedCoefficient c cut D a i j (k+p,s) * f (k+p+s,z.2.2)) := by
  let g := rareReturn_gapMixedBlock ν c cut D a i j f
  let G := tensorIncidentLp ν g
  have hG := Lp.coeFn_compMeasurePreserving g (tensorIncident_preserving ν)
  have h1 := (tensorIncident_preserving ν).quasiMeasurePreserving.ae
    (rareReturn_gapMixedBlock_ae ν c cut D a i j f)
  have ha := splitIncident_quasiPreserving (incidentMeasure ν)
  filter_upwards [rareReturn_gapVertexBlock_ae (incidentMeasure ν) cut D b V hVmeas C hC hV G,
    ha.ae hG, ha.ae h1] with z hb hg hfirst
  change rareReturn_gapVertexBlock (incidentMeasure ν) cut D b V hVmeas C hC hV G z = _
  rw [hb]
  change G (splitCoordinates z).2 = g _ at hg
  change g _ = _ at hfirst
  change rareReturn_gapVertexCoefficient cut D b V z.1 * G (splitCoordinates z).2 = _
  rw [hg, hfirst]
  rfl

/-- The tensor-daughter path has the same laboratory gain of two insertions.
It applies to either outgoing spin pair using the pointwise bound of the
corresponding vertex component. The external spectator measure is arbitrary
sigma-finite and the active incident wave is supported in `|k| ≤ R/L`. -/
theorem rareReturn_gapTensorTwoBlock_annular (c : Constants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
      (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j : Axis)
      (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
      (hV : ∀ z, rareReturn_gapShell cut D b z ≠ 0 →
        ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
      {L R : ℝ}, 0 < L → 0 < R → ∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      ‖rareReturn_gapTensorTwoBlock ν c cut D a b i j V hVmeas C hC hV f‖^2 ≤
        A * C^2 * R^4 * w^9 * v^5 / L^4 * ‖f‖^2 := by
  obtain ⟨K, hK, hB⟩ := rareReturn_gapMixedBlock_norm c
  let A := 4096 * K * (4 * Real.pi / 3) * 4^3
  refine ⟨A, by positivity, ?_⟩
  intro Y _ ν _ cut D a b i j V hVmeas C hC hV L R hL hR f hAnn w v
  let t := cutDyad D.first a
  let s := cutDyad D.first b
  let B := rareReturn_gapMixedBlock ν c cut D a i j
  let T := rareReturn_gapVertexBlock (incidentMeasure ν) cut D b V hVmeas C hC hV
  let P := rareReturn_gapTensorTwoBlock ν c cut D a b i j V hVmeas C hC hV
  have ht : 0 < t := cutDyad_pos _ _
  have hs : 0 < s := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos _ _
  have hv : 0 < v := gapWidth_pos _ _
  by_cases hwin : L/(4*R) < t*w ∧ t < 4*s*v
  · have htw : L < 4*R*t*w := by
      have h := (div_lt_iff₀ (by positivity : 0 < 4*R)).mp hwin.1
      nlinarith only [h]
    have hsv : L < 16*R*s*w*v := by
      have h := mul_lt_mul_of_pos_left hwin.2 (show 0 < 4*R*w by positivity)
      nlinarith only [htw, h]
    have hti : t⁻¹ ≤ 4*R*w/L := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht hL]
      nlinarith only [htw]
    have hsi : s⁻¹ ≤ 16*R*w*v/L := by
      rw [inv_eq_one_div, div_le_div_iff₀ hs hL]
      nlinarith only [hsv]
    have hn : ‖P f‖ ≤ (‖T‖ * ‖B‖) * ‖f‖ := by
      change ‖T (tensorIncidentLp ν (B f))‖ ≤ _
      rw [mul_assoc]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by rw [LinearIsometry.norm_map]; exact B.le_opNorm f) (norm_nonneg _))
    have h1 : ‖B‖^2 ≤ K * w^5 / t^2 := (hB ν cut D a i j).1
    have h2 : ‖T‖^2 ≤ (4 * Real.pi / 3) * C^2 * 4^3 * v^3 / s^2 :=
      (rareReturn_gapVertexBlock_norm (incidentMeasure ν) cut D b V hVmeas C hC hV).1
    have ht2 := pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hti 2
    have hs2 := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hsi 2
    calc
      ‖P f‖^2 ≤ ((‖T‖ * ‖B‖) * ‖f‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ (((4 * Real.pi / 3) * C^2 * 4^3 * v^3 / s^2) * (K * w^5 / t^2)) * ‖f‖^2 := by
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ = ((4 * Real.pi / 3) * C^2 * 4^3 * K * v^3 * w^5) *
          (s⁻¹ ^ 2 * t⁻¹ ^ 2) * ‖f‖^2 := by simp only [div_eq_mul_inv, inv_pow]; ring
      _ ≤ ((4 * Real.pi / 3) * C^2 * 4^3 * K * v^3 * w^5) *
          ((16*R*w*v/L)^2 * (4*R*w/L)^2) * ‖f‖^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hs2 ht2 (sq_nonneg _) (sq_nonneg _)) (by positivity)) (sq_nonneg _)
      _ = _ := by dsimp only [A]; ring
  · have hzero : P f = 0 := by
      apply Lp.ext
      let Q := splitIncident_quasiPreserving (incidentMeasure ν)
      have hP := (splitIncident_quasiPreserving ν).comp
        ((tensorIncident_preserving ν).quasiMeasurePreserving.comp Q)
      filter_upwards [rareReturn_gapTensorTwoBlock_ae ν c cut D a b i j V hVmeas C hC hV f,
        hP.ae hAnn, Lp.coeFn_zero ℂ 2 (splitMeasure (incidentMeasure ν))] with z hz hinc h0
      let x : SplitPlane := (z.1.1 + z.1.2, z.2.1)
      let y : SplitPlane := z.1
      let q : Space3 × Y := (x.1 + x.2, z.2.2)
      change P f z = rareReturn_gapVertexCoefficient cut D b V y *
        (rareReturn_gapMixedCoefficient c cut D a i j x * f q) at hz
      change f q ≠ 0 → ‖q.1‖ ≤ R/L at hinc
      rw [h0, hz, Pi.zero_apply]
      by_contra hp
      obtain ⟨hMy, hprod⟩ := mul_ne_zero_iff.mp hp
      obtain ⟨hMx, hq⟩ := mul_ne_zero_iff.mp hprod
      have hx : rareReturn_gapShell cut D a x ≠ 0 := by
        intro h; exact hMx (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
      have hy : rareReturn_gapShell cut D b y ≠ 0 := by
        intro h; exact hMy (by simp [rareReturn_gapVertexCoefficient, h])
      have hX := (rareReturn_gapShell_support cut D a x hx).2.2.1 2
      have hshape : (4*t*w)⁻¹ < ‖q.1‖ := by
        have hh : planeTriple x 2 = -(x.1+x.2) := by change -x.1-x.2 = _; abel
        simpa only [hh, norm_neg, q] using hX.1
      have htw := hshape.trans_le (hinc hq)
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hL] at htw
      have hm : ‖planeTriple x 0‖ = ‖planeTriple y 2‖ := by
        change ‖y.1+y.2‖ = ‖-y.1-y.2‖
        rw [show -y.1-y.2 = -(y.1+y.2) by abel, norm_neg]
      apply hwin
      refine ⟨(div_lt_iff₀ (show 0 < 4*R by positivity)).mpr ?_,
        (rareReturn_gapShell_overlap cut D a b x y 0 2 hx hy hm).1⟩
      nlinarith only [htw]
    rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

end QG.Scalar.Fields
