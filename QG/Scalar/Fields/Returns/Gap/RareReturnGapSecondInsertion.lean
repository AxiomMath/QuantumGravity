import QG.Scalar.Fields.Returns.Gap.RareReturnGapCompression

/-! Two physical splitting blocks sharing the momentum of the replaced leg. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private SplitPlane splitMeasure incidentMeasure splitCoordinates splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

private def nextIncident {Y : Type*} (q : Space3 × (Space3 × Y)) : SplitPlane × Y :=
  ((q.2.1, q.1), q.2.2)

private theorem nextIncident_preserving {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] :
    MeasurePreserving (nextIncident (Y := Y)) (incidentMeasure (incidentMeasure ν)) (splitMeasure ν) := by
  unfold splitMeasure
  rw [Measure.volume_eq_prod]
  have h := ((Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure Space3))).prod
    (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc (volume : Measure Space3) volume ν).symm MeasurableEquiv.prodAssoc)
  exact h

private def nextIncidentLp {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] :
    Lp ℂ 2 (splitMeasure ν) →ₗᵢ[ℂ] Lp ℂ 2 (incidentMeasure (incidentMeasure ν)) :=
  Lp.compMeasurePreservingₗᵢ ℂ nextIncident (nextIncident_preserving ν)

/-- The ordered mixed channel in which the scalar daughter of the first
splitting undergoes the second splitting. The first tensor daughter is now
a spectator, together with the original spectator variables. -/
def rareReturn_gapMixedTwoBlock {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j l m : Axis) :
    Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure (incidentMeasure ν)) :=
  (rareReturn_gapMixedBlock (incidentMeasure ν) c cut D b l m).comp
    ((nextIncidentLp ν).toContinuousLinearMap.comp (rareReturn_gapMixedBlock ν c cut D a i j))

theorem rareReturn_gapMixedTwoBlock_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j l m : Axis)
    (f : Lp ℂ 2 (incidentMeasure ν)) :
    rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f =ᵐ[splitMeasure (incidentMeasure ν)] fun z =>
      let k := z.1.1
      let p := z.1.2
      let s := z.2.1
      rareReturn_gapMixedCoefficient c cut D b l m (k,p) *
        (rareReturn_gapMixedCoefficient c cut D a i j (s,k+p) * f (s+(k+p),z.2.2)) := by
  let g := rareReturn_gapMixedBlock ν c cut D a i j f
  let G := nextIncidentLp ν g
  have hG := Lp.coeFn_compMeasurePreserving g (nextIncident_preserving ν)
  have h1 := (nextIncident_preserving ν).quasiMeasurePreserving.ae
    (rareReturn_gapMixedBlock_ae ν c cut D a i j f)
  have ha := splitIncident_quasiPreserving (incidentMeasure ν)
  filter_upwards [rareReturn_gapMixedBlock_ae (incidentMeasure ν) c cut D b l m G,
    ha.ae hG, ha.ae h1] with z hb hg hfirst
  change rareReturn_gapMixedBlock (incidentMeasure ν) c cut D b l m G z = _
  rw [hb]
  change G (splitCoordinates z).2 = g (nextIncident (splitCoordinates z).2) at hg
  change g (nextIncident (splitCoordinates z).2) = _ at hfirst
  change rareReturn_gapMixedCoefficient c cut D b l m z.1 * G (splitCoordinates z).2 = _
  rw [hg, hfirst]
  rfl

theorem rareReturn_gapMixedTwoBlock_norm {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j l m : Axis) :
    ‖rareReturn_gapMixedTwoBlock ν c cut D a b i j l m‖ ≤
      ‖rareReturn_gapMixedBlock (incidentMeasure ν) c cut D b l m‖ *
        ‖rareReturn_gapMixedBlock ν c cut D a i j‖ := by
  let R := (nextIncidentLp ν).toContinuousLinearMap
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact le_of_eq ((nextIncidentLp ν).norm_map x)
  let B := rareReturn_gapMixedBlock ν c cut D a i j
  let A := rareReturn_gapMixedBlock (incidentMeasure ν) c cut D b l m
  calc
    ‖A.comp (R.comp B)‖ ≤ ‖A‖ * ‖R.comp B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖R‖ * ‖B‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖A‖ * ‖B‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (norm_nonneg B)

/-- Two consecutive physical dyads sharing a momentum magnitude inherit
one another's frequency windows. The two dyads use the same `RareGapCut`. -/
theorem rareReturn_gapShell_overlap (cut : ShearCut) (D : RareGapCut) (a b : ℕ)
    (x y : SplitPlane) (i j : Fin 3)
    (hx : rareReturn_gapShell cut D a x ≠ 0) (hy : rareReturn_gapShell cut D b y ≠ 0)
    (hmatch : ‖planeTriple x i‖ = ‖planeTriple y j‖) :
    let t := cutDyad D.first a
    let s := cutDyad D.first b
    t < 4 * s * gapStageWidth D s ∧ s < 4 * t * gapStageWidth D t := by
  intro t s
  obtain ⟨_, hw, hX, _⟩ := rareReturn_gapShell_support cut D a x hx
  obtain ⟨_, hv, hY, _⟩ := rareReturn_gapShell_support cut D b y hy
  have hX' := hX i
  have hY' := hY j
  rw [← hmatch] at hY'
  have ht : 0 < t := cutDyad_pos _ _
  have hs : 0 < s := cutDyad_pos _ _
  constructor
  · have h := hY'.1.trans hX'.2
    rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ (by positivity) ht] at h
    simpa only [one_mul] using h
  · have h := hX'.1.trans hY'.2
    rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hs] at h
    simpa only [one_mul] using h

/-- On an incident wave bounded above by `R/L`, two ordered mixed
insertions have squared cost `C R^4 w₁^9 w₂^7 / L^4` on the actual pair
of physical dyads. No independent restriction on a spectator is required. -/
theorem rareReturn_gapMixedTwoBlock_annular (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
      (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j l m : Axis)
      {L R : ℝ}, 0 < L → 0 < R → ∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      ‖rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f‖ ^ 2 ≤
        C * R^4 * w^9 * v^7 / L^4 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hB⟩ := rareReturn_gapMixedBlock_norm c
  refine ⟨4096 * C^2, by positivity, ?_⟩
  intro Y _ ν _ cut D a b i j l m L R hL hR f hAnn w v
  let t := cutDyad D.first a
  let s := cutDyad D.first b
  let A := rareReturn_gapMixedTwoBlock ν c cut D a b i j l m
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
    let B := rareReturn_gapMixedBlock ν c cut D a i j
    let T := rareReturn_gapMixedBlock (incidentMeasure ν) c cut D b l m
    have ha : ‖A f‖ ≤ (‖T‖ * ‖B‖) * ‖f‖ :=
      (A.le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (rareReturn_gapMixedTwoBlock_norm ν c cut D a b i j l m) (norm_nonneg _))
    have h1 : ‖B‖ ^ 2 ≤ C * w ^ 5 / t ^ 2 := (hB ν cut D a i j).1
    have h2 : ‖T‖ ^ 2 ≤ C * v ^ 5 / s ^ 2 := (hB (incidentMeasure ν) cut D b l m).1
    calc
      ‖A f‖^2 ≤ ((‖T‖ * ‖B‖) * ‖f‖)^2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
      _ ≤ ((C * v^5 / s^2) * (C * w^5 / t^2)) * ‖f‖^2 := by
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ ≤ _ := by
        have ht2 := pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hti 2
        have hs2 := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hsi 2
        calc
          _ = C^2 * v^5 * w^5 * (s⁻¹ ^ 2 * t⁻¹ ^ 2) * ‖f‖^2 := by
            simp only [div_eq_mul_inv, inv_pow]; ring
          _ ≤ C^2 * v^5 * w^5 * ((16*R*w*v/L)^2 * (4*R*w/L)^2) * ‖f‖^2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hs2 ht2 (sq_nonneg _) (sq_nonneg _)) (by positivity)) (sq_nonneg _)
          _ = _ := by ring
  · have hzero : A f = 0 := by
      apply Lp.ext
      let Q := splitIncident_quasiPreserving (incidentMeasure ν)
      have hP := (splitIncident_quasiPreserving ν).comp
        ((nextIncident_preserving ν).quasiMeasurePreserving.comp Q)
      filter_upwards [rareReturn_gapMixedTwoBlock_ae ν c cut D a b i j l m f,
        hP.ae hAnn, Lp.coeFn_zero ℂ 2 (splitMeasure (incidentMeasure ν))] with z hz hinc h0
      let x : SplitPlane := (z.2.1, z.1.1 + z.1.2)
      let y : SplitPlane := z.1
      let q : Space3 × Y := (x.1 + x.2, z.2.2)
      change A f z = rareReturn_gapMixedCoefficient c cut D b l m y *
        (rareReturn_gapMixedCoefficient c cut D a i j x * f q) at hz
      change f q ≠ 0 → ‖q.1‖ ≤ R/L at hinc
      rw [h0, hz, Pi.zero_apply]
      by_contra hp
      obtain ⟨hMy, hprod⟩ := mul_ne_zero_iff.mp hp
      obtain ⟨hMx, hq⟩ := mul_ne_zero_iff.mp hprod
      have hx : rareReturn_gapShell cut D a x ≠ 0 := by
        intro h; exact hMx (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
      have hy : rareReturn_gapShell cut D b y ≠ 0 := by
        intro h; exact hMy (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
      have hX := (rareReturn_gapShell_support cut D a x hx).2.2.1 2
      have hshape : (4*t*w)⁻¹ < ‖q.1‖ := by
        have hh : planeTriple x 2 = -(x.1+x.2) := by change -x.1-x.2 = _; abel
        simpa only [hh, norm_neg, q] using hX.1
      have htw := hshape.trans_le (hinc hq)
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hL] at htw
      have hm : ‖planeTriple x 1‖ = ‖planeTriple y 2‖ := by
        change ‖y.1+y.2‖ = ‖-y.1-y.2‖
        rw [show -y.1-y.2 = -(y.1+y.2) by abel, norm_neg]
      apply hwin
      refine ⟨(div_lt_iff₀ (show 0 < 4*R by positivity)).mpr ?_,
        (rareReturn_gapShell_overlap cut D a b x y 1 2 hx hy hm).1⟩
      nlinarith only [htw]
    rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

end QG.Scalar.Fields
