import QG.Scalar.Fields.Returns.Gap.RareReturnGapAdjoint
import QG.Scalar.Fields.Returns.Gap.RareReturnGapVertexBlock

/-! Bounds for the ordered physical shell rows on an incident upper
energy cut, with the same Lebesgue spectator measure in both directions. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private fibreCoordinates fibreCoordinates_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapAdjoint
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell

section Shell

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
variable (cut : ShearCut) (D : RareGapCut) (n : ℕ)
variable {K : SplitPlane → ℂ} (hK : ∀ z, K z ≠ 0 → rareReturn_gapShell cut D n z ≠ 0)

local notation "t" => cutDyad D.first n
local notation "w" => gapStageWidth D (cutDyad D.first n)

include hK in
private theorem orderedShell_incident (z : SplitPlane) (hz : K z ≠ 0) :
    (4*t*w)⁻¹ < ‖z.1+z.2‖ ∧ (4*t*w)⁻¹ < ‖z.1‖ := by
  have hh := (rareReturn_gapShell_support cut D n z (hK z hz)).2.2.1
  refine ⟨?_, (hh 0).1⟩
  simpa only [show planeTriple z 2 = -(z.1 + z.2) by change -z.1-z.2 = _; abel, norm_neg]
    using (hh 2).1

private theorem orderedShell_inv_dyad_le {R : ℝ} (hR : (4*t*w)⁻¹ < R) :
    1 / t ≤ 4*w*R := by
  have ht := cutDyad_pos D.first n
  have hw := gapWidth_pos D t
  rw [div_le_iff₀ ht]
  have hl : 1 < R*(4*t*w) := (div_lt_iff₀ (by positivity : 0 < 4*t*w)).mp
    (by simpa only [inv_eq_one_div] using hR)
  nlinarith only [hl]

include hK in
private theorem orderedShell_leg_bound (z : SplitPlane) (hz : K z ≠ 0)
    {R : ℝ} (hR : (4*t*w)⁻¹ < R) (j : Fin 3) :
    ‖planeTriple z j‖ ≤ 4*w*R :=
  ((rareReturn_gapShell_support cut D n z (hK z hz)).2.2.1 j).2.le.trans
    (by simpa only [inv_eq_one_div] using orderedShell_inv_dyad_le D n hR)

variable {B : Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν)}
variable (hUp : ∀ f : Lp ℂ 2 (incidentMeasure ν), B f =ᵐ[splitMeasure ν]
  fun z => K z.1 * f (z.1.1+z.1.2,z.2))
variable (hDown : ∀ g : Lp ℂ 2 (splitMeasure ν), B.adjoint g =ᵐ[incidentMeasure ν]
  fun x => ∫ k : Space3, conj (K (k,x.1-k)) * g ((k,x.1-k),x.2))

include hK hUp in
private theorem orderedShell_up_support {R : ℝ}
    (f : Lp ℂ 2 (incidentMeasure ν))
    (hf : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R) :
    ∀ᵐ z ∂splitMeasure ν, B f z ≠ 0 →
      ‖z.1.1‖ ≤ 4*w*R ∧ ‖z.1.2‖ ≤ 4*w*R := by
  filter_upwards [hUp f, (splitIncident_quasiPreserving ν).ae hf] with z hz hi hout
  change f (z.1.1+z.1.2,z.2) ≠ 0 → ‖z.1.1+z.1.2‖ ≤ R at hi
  rw [hz] at hout
  obtain ⟨hzK,hfz⟩ := mul_ne_zero_iff.mp hout
  have hR := (orderedShell_incident cut D n hK z.1 hzK).1.trans_le (hi hfz)
  exact ⟨orderedShell_leg_bound cut D n hK z.1 hzK hR 0,
    orderedShell_leg_bound cut D n hK z.1 hzK hR 1⟩

include hK hDown in
private theorem orderedShell_down_support {R : ℝ}
    (g : Lp ℂ 2 (splitMeasure ν))
    (hg : ∀ᵐ z ∂splitMeasure ν, g z ≠ 0 → ‖z.1.1‖ ≤ R) :
    ∀ᵐ x ∂incidentMeasure ν, B.adjoint g x ≠ 0 → ‖x.1‖ ≤ 4*w*R := by
  have h := (fibreCoordinates_preserving ν).quasiMeasurePreserving.ae hg
  filter_upwards [hDown g, Measure.ae_ae_of_ae_prod h] with x hx hh hout
  by_contra! hparent
  apply hout
  have he : (fun k : Space3 => conj (K (k,x.1-k)) * g ((k,x.1-k),x.2)) =ᵐ[volume] 0 := by
    filter_upwards [hh] with k hk
    by_contra hne
    obtain ⟨hkK,hgk⟩ := mul_ne_zero_iff.mp hne
    have hkK' : K (k,x.1-k) ≠ 0 := fun hz => hkK (by simp [hz])
    change g ((k,x.1-k),x.2) ≠ 0 → ‖k‖ ≤ R at hk
    have hR := (orderedShell_incident cut D n hK (k,x.1-k) hkK').2.trans_le (hk hgk)
    have hp := orderedShell_leg_bound cut D n hK (k,x.1-k) hkK' hR 2
    change ‖-k-(x.1-k)‖ ≤ 4*w*R at hp
    rw [show -k-(x.1-k) = -x.1 by abel, norm_neg] at hp
    exact (not_le_of_gt hparent) hp
  exact hx.trans ((integral_congr_ae he).trans (integral_zero Space3 ℂ))

include hK hUp in
private theorem orderedShell_up_zero {R : ℝ} (hR : R ≤ (4*t*w)⁻¹)
    (f : Lp ℂ 2 (incidentMeasure ν))
    (hf : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R) : B f = 0 := by
  apply Lp.ext
  filter_upwards [hUp f, (splitIncident_quasiPreserving ν).ae hf,
    Lp.coeFn_zero ℂ 2 (splitMeasure ν)] with z hz hi hzero
  change f (z.1.1+z.1.2,z.2) ≠ 0 → ‖z.1.1+z.1.2‖ ≤ R at hi
  rw [hz, hzero]
  by_contra h
  obtain ⟨hzK,hfz⟩ := mul_ne_zero_iff.mp h
  exact (not_lt_of_ge ((hi hfz).trans hR)) ((orderedShell_incident cut D n hK z.1 hzK).1)

include hK hDown in
private theorem orderedShell_down_zero {R : ℝ} (hR : R ≤ (4*t*w)⁻¹)
    (g : Lp ℂ 2 (splitMeasure ν))
    (hg : ∀ᵐ z ∂splitMeasure ν, g z ≠ 0 → ‖z.1.1‖ ≤ R) : B.adjoint g = 0 := by
  have h := (fibreCoordinates_preserving ν).quasiMeasurePreserving.ae hg
  apply Lp.ext
  filter_upwards [hDown g, Measure.ae_ae_of_ae_prod h, Lp.coeFn_zero ℂ 2 (incidentMeasure ν)]
    with x hx hh hzero
  rw [hx, hzero]
  have he : (fun k : Space3 => conj (K (k,x.1-k)) * g ((k,x.1-k),x.2)) =ᵐ[volume] 0 := by
    filter_upwards [hh] with k hk
    by_contra hne
    obtain ⟨hkK,hgk⟩ := mul_ne_zero_iff.mp hne
    have hkK' : K (k,x.1-k) ≠ 0 := fun hz => hkK (by simp [hz])
    change g ((k,x.1-k),x.2) ≠ 0 → ‖k‖ ≤ R at hk
    exact (not_lt_of_ge ((hk hgk).trans hR)) ((orderedShell_incident cut D n hK (k,x.1-k) hkK').2)
  exact (integral_congr_ae he).trans (integral_zero Space3 ℂ)

include hK hUp hDown in
private theorem orderedShell_on_radius {M R : ℝ}
    (hM : 0 ≤ M) (hB : ‖B‖ ≤ M * (1 / t)) (hR : 0 ≤ R) :
    let price := M * (4*w*R)
    (∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R) → ‖B f‖ ≤ price * ‖f‖) ∧
    (∀ g : Lp ℂ 2 (splitMeasure ν),
      (∀ᵐ z ∂splitMeasure ν, g z ≠ 0 → ‖z.1.1‖ ≤ R) → ‖B.adjoint g‖ ≤ price * ‖g‖) := by
  intro price
  have hw := gapWidth_pos D t
  have hp : 0 ≤ price := by dsimp only [price]; positivity
  by_cases he : R ≤ (4*t*w)⁻¹
  · constructor
    · intro f hf
      rw [orderedShell_up_zero ν cut D n hK hUp he f hf, norm_zero]
      positivity
    · intro g hg
      rw [orderedShell_down_zero ν cut D n hK hDown he g hg, norm_zero]
      positivity
  have hi := orderedShell_inv_dyad_le D n (lt_of_not_ge he)
  have hb : ‖B‖ ≤ price := hB.trans (mul_le_mul_of_nonneg_left hi hM)
  have hb' : ‖B.adjoint‖ ≤ price := (LinearIsometryEquiv.norm_map _ _).le.trans hb
  exact ⟨fun f _ => (B.le_opNorm f).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),
    fun g _ => (B.adjoint.le_opNorm g).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))⟩

end Shell

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
variable (cut : ShearCut) (D : RareGapCut) (n : ℕ)

/-- Each vertex shell contributes at most a constant times
`R w^(5/2)` on an incident radius bound `R`. In the reverse direction
the first daughter is the incoming leg used for that bound. -/
theorem rareReturn_ordered_vertex_on_radius (V : SplitPlane → ℂ) (hVmeas : Measurable V)
    (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    {R : ℝ} (hR : 0 ≤ R) :
    let w := gapStageWidth D (cutDyad D.first n)
    let B := rareReturn_gapVertexBlock ν cut D n V hVmeas C hC hV
    let price := Real.sqrt ((4 * Real.pi / 3) * C^2 * 4^3 * w^3) * (4*w*R)
    (∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R) → ‖B f‖ ≤ price * ‖f‖) ∧
    (∀ g : Lp ℂ 2 (splitMeasure ν),
      (∀ᵐ z ∂splitMeasure ν, g z ≠ 0 → ‖z.1.1‖ ≤ R) → ‖B.adjoint g‖ ≤ price * ‖g‖) := by
  intro w B price
  let t := cutDyad D.first n
  let K := rareReturn_gapVertexCoefficient cut D n V
  let M := (4 * Real.pi / 3) * C^2 * 4^3 * w^3
  have hK (z : SplitPlane) (hz : K z ≠ 0) : rareReturn_gapShell cut D n z ≠ 0 :=
    fun h => hz (by simp [K, rareReturn_gapVertexCoefficient, h])
  have hDown (g : Lp ℂ 2 (splitMeasure ν)) :
      B.adjoint g =ᵐ[incidentMeasure ν] fun x =>
        ∫ k : Space3, conj (K (k,x.1-k)) * g ((k,x.1-k),x.2) := by
    dsimp only [B, rareReturn_gapVertexBlock]
    exact rareReturn_splitBlock_adjoint_ae ν _ _ _ g
  have hM : 0 ≤ M := by
    have hw : 0 < w := gapWidth_pos D t
    dsimp only [M]
    positivity
  have hB : ‖B‖ ≤ Real.sqrt M * (1/t) := by
    have ht : 0 < t := cutDyad_pos D.first n
    have hn := (rareReturn_gapVertexBlock_norm ν cut D n V hVmeas C hC hV).1
    change ‖B‖^2 ≤ M/t^2 at hn
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt M * (1/t))).mp
    rwa [mul_pow, Real.sq_sqrt hM, div_pow, one_pow, mul_one_div]
  exact orderedShell_on_radius ν cut D n hK
    (rareReturn_gapVertexBlock_ae ν cut D n V hVmeas C hC hV) hDown (Real.sqrt_nonneg M) hB hR

/-- Both directions of the original mixed coefficient have an incident
radius price. Its two daughter slots and merged parent retain the
corresponding shell support bounds. -/
theorem rareReturn_ordered_mixed_on_radius (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i j : Axis) {R : ℝ}, 0 ≤ R →
      let w := gapStageWidth D (cutDyad D.first n)
      let B := rareReturn_gapMixedBlock ν c cut D n i j
      let price := Real.sqrt (C*w^5) * (4*w*R)
      (∀ f : Lp ℂ 2 (incidentMeasure ν),
        (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R) →
        ‖B f‖ ≤ price * ‖f‖ ∧ (∀ᵐ z ∂splitMeasure ν, B f z ≠ 0 →
          ‖z.1.1‖ ≤ 4*w*R ∧ ‖z.1.2‖ ≤ 4*w*R)) ∧
      (∀ g : Lp ℂ 2 (splitMeasure ν),
        (∀ᵐ z ∂splitMeasure ν, g z ≠ 0 → ‖z.1.1‖ ≤ R) →
        ‖B.adjoint g‖ ≤ price * ‖g‖ ∧ (∀ᵐ x ∂incidentMeasure ν,
          B.adjoint g x ≠ 0 → ‖x.1‖ ≤ 4*w*R)) := by
  obtain ⟨C, hC, hnorm⟩ := rareReturn_gapMixedBlock_norm c
  refine ⟨C, hC, ?_⟩
  intro n i j R hR w B price
  let t := cutDyad D.first n
  let K := rareReturn_gapMixedCoefficient c cut D n i j
  have hK (z : SplitPlane) (hz : K z ≠ 0) : rareReturn_gapShell cut D n z ≠ 0 :=
    fun h => hz (by simp [K, rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
  have hUp := rareReturn_gapMixedBlock_ae ν c cut D n i j
  have hDown (g : Lp ℂ 2 (splitMeasure ν)) :
      B.adjoint g =ᵐ[incidentMeasure ν] fun x =>
        ∫ k : Space3, conj (K (k,x.1-k)) * g ((k,x.1-k),x.2) := by
    dsimp only [B, rareReturn_gapMixedBlock]
    exact rareReturn_splitBlock_adjoint_ae ν _ _ _ g
  have hB : ‖B‖ ≤ Real.sqrt (C*w^5) * (1/t) := by
    have ht : 0 < t := cutDyad_pos D.first n
    have hw : 0 < w := gapWidth_pos D t
    have hn := (hnorm ν cut D n i j).1
    change ‖B‖^2 ≤ C*w^5/t^2 at hn
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt (C*w^5) * (1/t))).mp
    rwa [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, mul_one_div]
  have h := orderedShell_on_radius ν cut D n hK hUp hDown (Real.sqrt_nonneg _) hB hR
  exact ⟨fun f hf => ⟨h.1 f hf, orderedShell_up_support ν cut D n hK hUp f hf⟩,
    fun g hg => ⟨h.2 g hg, orderedShell_down_support ν cut D n hK hDown g hg⟩⟩

end QG.Scalar.Fields
