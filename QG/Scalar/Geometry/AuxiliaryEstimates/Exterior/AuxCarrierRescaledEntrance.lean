import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock

/-! The localized physical entrance supplies the high rescaled norms
with the original weak-scale powers and no cutoff price. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_le_ordinary from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

/-- The already localized harmonic data pay the rescaled entrance norm
at every order up to the harmonic source order. -/
theorem carrierRescaledNorm_entranceMode_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {r s : ℕ} (hrs : 2*r ≤ s) (v : CylinderL2) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => f p.1 p.2) :
    carrierRescaledNorm ε r (fun l k => v (l,k)) ≤ modeSourceNorm s 2 f := by
  refine (carrierRescaledNorm_le_ordinary hε hε₁ r v).trans ?_
  have he : cylinderWeightedMode r (fun l k => v (l,k)) =ᵐ[phaseFrequencyMeasure]
      cylinderWeightedMode r f := by
    filter_upwards [hv] with p hp
    simp only [cylinderWeightedMode, hp]
  rw [eLpNorm_congr_ae he]
  exact (cylinderL2_le_modeSourceNorm_two r hf).trans (modeSourceNorm_order_mono hrs 2 f)

/-- The same entrance constants work at each projection and at every
positive envelope scale at most one. -/
theorem carrierRescaledNorm_projectedEntranceMode_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {r s : ℕ} (hrs : 2*r ≤ s) (n : ℕ) (v : CylinderL2) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => f p.1 p.2) :
    carrierRescaledNorm ε r (fun l k => cylinderCut n v (l,k)) ≤ modeSourceNorm s 2 f :=
  (carrierRescaledNorm_cut_le ε r n v).trans (carrierRescaledNorm_entranceMode_le hε hε₁ hrs v hf hv)

/-- The constrained localized Cauchy entrance has quadratic high
configuration norms and linear high rate norms through order 44. The
configuration and rate witnesses are exactly those used by the cutoff
flow, and the same bounds hold at every Fourier projection. -/
theorem exists_initialCarrierProjectedEntrance_rescaled (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B)
    {p : Space3} (β : ContDiffBump p) :
    ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
      ∃ a : ReducedComponent → HarmonicLp 1, ∃ z₀ : ReducedComponent → CylinderL2,
      ∃ v₀ : ReducedRate → CylinderL2,
        (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
        (∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ j x, x ∈ Metric.ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
          (∀ (k : ReducedRate) x, x ∈ Metric.ball p β.rIn →
            evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))) ∧
        (∀ j l, sourceDensity 45 (a j) l =ᵐ[volume] V j l) ∧
        (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun x => V j x.1 x.2) ∧
        (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun x => G k x.1 x.2) ∧
        P.Fits 45 a ∧ M.Fits 45 a ∧ ‖cylinderMassSource M 45 a‖ < 1/2 ∧
        (∀ n (i : Axis) (j : ReducedComponent),
          cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) ∧
        (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {r : ℕ}, 2*r ≤ 45 →
          (∀ j, carrierRescaledNorm ε r (sourceDensity 45 (a j)) ≤
            C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
          (∀ n k, carrierRescaledNorm ε r (fun l ξ => cylinderCut n (v₀ k) (l,ξ)) ≤
            C₁ * ENNReal.ofReal (weakScale S))) := by
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,hData⟩ := exists_initialCarrierProjectedEntrance c P M hB β
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  filter_upwards [hData] with S hS
  intro Q u hu
  obtain ⟨V,G,hV,hG,hVr,hGr,hVn,hGn,hSlow,hTraces,a,z₀,v₀,ha,hz,hv,hP,hM,hmass,hComp⟩ := hS Q u hu
  refine ⟨V,G,a,z₀,v₀,hVr,hGr,hSlow,hTraces,ha,hz,hv,hP,hM,hmass,hComp,?_⟩
  intro ε hε hε₁ r hr
  constructor
  · intro j
    have hCyl := cylinder_ae_of_mode (sourceDensity_measurable 45 (a j)) (hV j) (ha j)
    have he : cylinderRescaledMode ε r (sourceDensity 45 (a j)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε r (fun l k => z₀ j (l,k)) := by
      filter_upwards [hCyl, hz j] with p hp hq
      simp only [cylinderRescaledMode, hp, hq]
    unfold carrierRescaledNorm
    rw [eLpNorm_congr_ae he]
    exact (carrierRescaledNorm_entranceMode_le hε hε₁ hr (z₀ j) (hV j) (hz j)).trans (hVn j 2 (Or.inr rfl))
  · intro n k
    exact (carrierRescaledNorm_projectedEntranceMode_le hε hε₁ hr n (v₀ k) (hG k) (hv k)).trans
      (hGn k 2 (Or.inr rfl))

end QG.Scalar.Geometry.AuxiliaryPrice
