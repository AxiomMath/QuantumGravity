import QG.Scalar.Scattering.Collision.Angular.FullMixedPacketComparison
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketFibreGraph
import QG.Scalar.Scattering.Collision.Mixed.MixedRestDuhamelKernel

/-! Scalar matrix elements of the full mixed Duhamel correction and their
transport between the positive mass cut and physical total momentum. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace Interval ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private continuous_triangle_inner continuous_imaginary_exponential
  from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamelLimit

private theorem isCompact_mixedDuhamelTimes : IsCompact mixedDuhamelTimes := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    |>.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  · exact fun _ hs =>
      ⟨⟨hs.1, hs.2.1.trans hs.2.2⟩, ⟨hs.1.trans hs.2.1, hs.2.2⟩⟩

private theorem integral_mixedDuhamelMeasure {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    (∫ t, F t ∂mixedDuhamelMeasure) =
      ∫ s₂ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..s₂, F (s₁,s₂) := by
  let I := Icc (0 : ℝ) 1
  let G := mixedDuhamelTimes.indicator F
  have hG : Integrable G ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff measurableSet_mixedDuhamelTimes).mpr
      (hF.continuousOn.integrableOn_compact isCompact_mixedDuhamelTimes)
  have hs (s₂ : ℝ) :
      (fun s₁ => G (s₁,s₂)) =
        if s₂ ∈ I then (Icc 0 s₂).indicator (fun s₁ => F (s₁,s₂)) else 0 := by
    funext s₁
    change mixedDuhamelTimes.indicator F (s₁,s₂) =
      (if s₂ ∈ I then (Icc 0 s₂).indicator (fun s₁ => F (s₁,s₂)) else 0) s₁
    by_cases h₂ : s₂ ∈ I
    · rw [ite_eq_left h₂]
      have hmem : (s₁,s₂) ∈ mixedDuhamelTimes ↔ s₁ ∈ Icc (0 : ℝ) s₂ :=
        ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,h₂.2⟩⟩
      by_cases h₁ : s₁ ∈ Icc (0 : ℝ) s₂
      · rw [indicator_of_mem (hmem.mpr h₁), indicator_of_mem h₁]
      · rw [indicator_of_notMem (hmem.not.mpr h₁), indicator_of_notMem h₁]
    · have h₁ : (s₁,s₂) ∉ mixedDuhamelTimes :=
        fun h => h₂ ⟨h.1.trans h.2.1,h.2.2⟩
      rw [ite_eq_right h₂, indicator_of_notMem h₁, Pi.zero_apply]
  rw [mixedDuhamelMeasure, ← integral_indicator measurableSet_mixedDuhamelTimes]
  change (∫ t, G t ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm G hG]
  have h_outer : (fun s₂ => ∫ s₁, G (s₁,s₂)) =
      I.indicator (fun s₂ => ∫ s₁ in (0 : ℝ)..s₂, F (s₁,s₂)) := by
    funext s₂
    rw [hs s₂]
    by_cases h₂ : s₂ ∈ I
    · rw [ite_eq_left h₂, indicator_of_mem h₂, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h₂.1]
    · rw [ite_eq_right h₂, indicator_of_notMem h₂, integral_zero']
  rw [h_outer, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private theorem inner_crossing_triangle
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B V : H →L[ℂ] H) (G : ℝ → H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hG : ∀ w, Continuous (fun t => G t w))
    (hGn : ∀ t w, ‖G t w‖ = ‖w‖) (f g : H) :
    let U (s : ℝ) : H →L[ℂ] H := exp (s • (Complex.I • B))
    ⟪g, -(∫ s₂ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..s₂,
      (U (1-s₂) * V.adjoint * G (s₂-s₁) * V * U s₁) f)⟫_ℂ =
      -(∫ s, ⟪V (U (s.2-1) g), G (s.2-s.1) (V (U s.1 f))⟫_ℂ ∂mixedDuhamelMeasure) := by
  intro U
  have hU : Continuous U := continuous_imaginary_exponential B
  have hUa (s : ℝ) : (U s).adjoint = U (-s) := by
    let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
    change star (exp (s • (Complex.I • B))) = exp ((-s) • (Complex.I • B))
    rw [star_exp, star_smul, star_smul, hB.star_eq]
    change exp (s • (starRingEnd ℂ) Complex.I • B) = _
    simp only [Complex.conj_I, neg_smul, smul_neg]
  have hjoint : Continuous (fun z : ℝ × H => G z.1 z.2) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp (hG z.2).continuousAt
      (ε / 2) (by positivity)
    refine ⟨min d (ε / 2), lt_min hd (by positivity), ?_⟩
    intro w hw
    rw [Prod.dist_eq, max_lt_iff] at hw
    have hleft : dist (G w.1 w.2) (G w.1 z.2) = dist w.2 z.2 := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hGn]
    calc
      _ ≤ dist (G w.1 w.2) (G w.1 z.2) + dist (G w.1 z.2) (G z.1 z.2) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [hleft]
        exact add_lt_add (hw.2.trans_le (min_le_right _ _)) (hclose (hw.1.trans_le (min_le_left _ _)))
      _ = ε := by ring
  let W (s : ℝ × ℝ) := U (1 - s.1) (V.adjoint (G (s.1-s.2) (V (U s.2 f))))
  have hmid : Continuous (fun s : ℝ × ℝ => G (s.1-s.2) (V (U s.2 f))) :=
    hjoint.comp ((continuous_fst.sub continuous_snd).prodMk
      (V.continuous.comp ((hU.comp continuous_snd).clm_apply continuous_const)))
  have hW : Continuous W :=
    (hU.comp (continuous_const.sub continuous_fst)).clm_apply (V.adjoint.continuous.comp hmid)
  let L := innerSL ℂ g
  let F (s : ℝ × ℝ) := ⟪V (U (s.2 - 1) g), G (s.2-s.1) (V (U s.1 f))⟫_ℂ
  have hpair (s₂ s₁ : ℝ) : L (W (s₂,s₁)) = F (s₁,s₂) := by
    change ⟪g, U (1-s₂) (V.adjoint (G (s₂-s₁) (V (U s₁ f))))⟫_ℂ = _
    rw [← (U (1-s₂)).adjoint_inner_left _ g, hUa, V.adjoint_inner_right, neg_sub]
  have hF : Continuous F := by
    have he : F = fun s : ℝ × ℝ => L (W s.swap) := funext fun s => (hpair s.2 s.1).symm
    rw [he]
    exact L.continuous.comp (hW.comp continuous_swap)
  change L (-(∫ s₂ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..s₂, W (s₂,s₁))) =
    -(∫ s, F s ∂mixedDuhamelMeasure)
  rw [map_neg, neg_inj, integral_mixedDuhamelMeasure hF]
  have houter : Continuous (fun s₂ : ℝ => ∫ s₁ in (0 : ℝ)..s₂, W (s₂,s₁)) :=
    continuous_triangle_inner hW
  rw [← L.intervalIntegral_comp_comm (houter.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro s₂ _
  change L (∫ s₁ in (0 : ℝ)..s₂, W (s₂,s₁)) =
    ∫ s₁ in (0 : ℝ)..s₂, F (s₁,s₂)
  have hinner : Continuous (fun s₁ => W (s₂,s₁)) :=
    hW.comp (continuous_const.prodMk continuous_id)
  rw [← L.intervalIntegral_comp_comm (hinner.intervalIntegrable 0 s₂)]
  exact intervalIntegral.integral_congr fun s₁ _ => hpair s₂ s₁

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable (h : FullCollisionCoreBounds p A)

/-- At unit time the full collision defect is the negative scalar triangle
integral. The detected column runs at time s₂−1 and the incident column
at time s₁. The middle is the full lab-energy band evolution. -/
theorem mixedTest_fullCollision_scalarTriangle (hreserve : OrdinaryBandReserve p A)
    {D m δ : ℝ} (hD : m + δ ≤ D) (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m / 4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    let f := p.inject 2 (mixedTest m δ u)
    let g := p.inject 2 (mixedTest m δ v)
    let B := h.mixedBandDiagonal D
    let V := h.mixedBandCrossing D
    let U (s : ℝ) := exp (s • (Complex.I • B))
    ⟪g, (collision h.fullSignedRealization 1 - 1) f⟫_ℂ -
      ⟪g, (exp (Complex.I • B) - 1) f⟫_ℂ =
      -(∫ s, ⟪V (U (s.2 - 1) g),
        h.fullBandEvolution D (s.2 - s.1) (V (U s.1 f))⟫_ℂ ∂mixedDuhamelMeasure) := by
  intro f g B V U
  let E := h.fullSignedFamily h.baseEnergyFamily (mem_energyBelow (x := x))
  let G := h.fullBandEvolution D
  have hG (w : x.H.E) : Continuous (fun t => G t w) := E.continuous D w
  have hGn (t : ℝ) (w : x.H.E) : ‖G t w‖ = ‖w‖ :=
    (E.cutoffGroup D t).norm_map w
  have hP := (fullMixedBandProjection_selfAdjoint x D).star_eq
  have hB : IsSelfAdjoint B := by
    change star (h.mixedBandDiagonal D) = h.mixedBandDiagonal D
    rw [← h.mixedBandDiagonal_eq D (by decide : 2 ≤ 2), star_mul, star_mul, hP,
      (h.fullBandCompression_selfAdjoint D 2).star_eq, mul_assoc]
  exact (h.mixedTest_fullCollision_correction hreserve hD hm hδ hδm hu hv).trans
    (inner_crossing_triangle B V G hB hG hGn f g)

end FullCollisionCoreBounds

namespace AnnularFrame
open Canonical.CellFrame Canonical.LogMass

open private occupationFubini_massCutRestSections
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMassSections
open private fockVelocityRest_eq_zero_iff from QG.Scalar.Scattering.Collision.Mixed.MixedPacketFibreGraph
open private measurable_massVelocityDensity from QG.Scalar.Scattering.Collision.Mixed.MixedPacketDisintegration

/-- If the physical number-two projection vanishes, the occupation-zero
component of the corresponding positive-mass section vanishes almost everywhere. -/
theorem ae_massCutRestSections_two_eq_zero {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {floor : ℝ} (hFloor : 0 < floor) (u : massCutFock x floor)
    (h₂ : x.F.number.P {(2 : ℝ)} u.val = 0) :
    ∀ᵐ t ∂velocityMassBaseMeasure, massCutRestSections x ϑ hFloor u t 0 = 0 := by
  let F := massCutRestSections x ϑ hFloor u
  have hwave : x.F.wave (2+0) u.val =ᵐ[volume] 0 := by
    have hcount := x.F.count {(2 : ℝ)} (measurableSet_singleton _) 2 u.val
    rw [h₂] at hcount
    have hzero : x.F.wave 2 0 =ᵐ[volume] 0 :=
      Fields.wave_zero ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ 2
    filter_upwards [hcount, hzero] with q hq hz
    change x.F.wave 2 u.val q = 0
    simpa only [Nat.cast_ofNat, mem_singleton_iff, ite_true, hz, Pi.zero_apply] using hq.symm
  have hz := (fockVelocityRest_eq_zero_iff x ϑ 0 u.val).mpr hwave
  have hcoord : massCutCommonCoordinates x ϑ hFloor u 0 = 0 := by
    rw [massCutCommonCoordinates_apply, hz, map_zero]
  have hfub : occupationFubini velocityMassBaseMeasure F 0 = 0 := by
    rw [occupationFubini_massCutRestSections x ϑ hFloor u 0, hcoord, map_zero]
    rfl
  exact (ae_occupationFubini velocityMassBaseMeasure F 0).symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp hfub)

/-- The two-particle coefficient also vanishes in the physical fibre
at the reconstructed timelike total. -/
theorem ae_massCutRestSections_physical_two_eq_zero {c : Constants} (x : Realized c)
    (ϑ : Cutoff) {floor : ℝ} (hFloor : 0 < floor) (u : massCutFock x floor)
    (h₂ : x.F.number.P {(2 : ℝ)} u.val = 0) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      fixedTotalOccupationSumUnitary (massVelocityTotal ϑ t) (massVelocityTotal_future ϑ t)
        (massCutRestSections x ϑ hFloor u t) 0 = 0 := by
  filter_upwards [ae_massCutRestSections_two_eq_zero x ϑ hFloor u h₂] with t ht
  rw [fixedTotalOccupationSumUnitary_apply, ht]
  exact (fixedTotalOccupationUnitary 0 (massVelocityTotal ϑ t) (massVelocityTotal_future ϑ t)).map_zero

/-- Recover the canonically normalized total-momentum average of a pairing
from its representation in mass-cut sections with the common square-root
density and the same narrow envelope on the two columns. -/
theorem massCut_inner_eq_restWeight_average {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {floor m δ : ℝ} (hFloor : 0 < floor) (u v : massCutFock x floor) {b : Four → ℂ}
    (hb : AEStronglyMeasurable (fun P => restWeight m δ P ^ 2 • b P)
      ((volume : Measure Four).restrict futureCone))
    (hpair : ∀ᵐ t ∂velocityMassBaseMeasure,
      ⟪massCutRestSections x ϑ hFloor v t, massCutRestSections x ϑ hFloor u t⟫_ℂ =
        (velocityMassScale ϑ 0 t.1 ^ 2 * restWeight m δ (massVelocityTotal ϑ t) ^ 2) •
          b (massVelocityTotal ϑ t)) :
    ⟪v.val, u.val⟫_ℂ =
      ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • b P := by
  let F (P : Four) := restWeight m δ P ^ 2 • b P
  let e := measurePreserving_massVelocityTotal ϑ
  have htop : ∀ᵐ t : VelocityMassBase ∂velocityMassBaseMeasure,
      ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hnorm : AEStronglyMeasurable F (conservingNormalization • volume.restrict futureCone) :=
    hb.smul_measure conservingNormalization
  have hconst : conservingNormalization.toReal = (((2 * Real.pi)^4)⁻¹) := by
    unfold conservingNormalization
    exact ENNReal.toReal_ofReal (by positivity)
  calc
    _ = ⟪massCutRestSections x ϑ hFloor v, massCutRestSections x ϑ hFloor u⟫_ℂ :=
      ((massCutRestSections x ϑ hFloor).inner_map_map v u).symm
    _ = ∫ t, velocityMassScale ϑ 0 t.1 ^ 2 • F (massVelocityTotal ϑ t)
        ∂velocityMassBaseMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hpair] with t ht
      simpa only [F, smul_smul] using ht
    _ = ∫ t, F (massVelocityTotal ϑ t) ∂velocityMassBaseMeasure.withDensity
        (fun t => ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_massVelocityDensity ϑ) htop]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
    _ = ∫ P, F P ∂conservingNormalization • volume.restrict futureCone := by
      rw [← e.map_eq, integral_map e.measurable.aemeasurable (e.map_eq ▸ hnorm)]
    _ = _ := by
      rw [integral_smul_measure, hconst, ← integral_smul]
      simp only [F, smul_smul]

end AnnularFrame
end QG.Scalar.Scattering
