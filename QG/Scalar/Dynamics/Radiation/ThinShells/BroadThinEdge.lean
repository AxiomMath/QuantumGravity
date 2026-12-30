import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinCenter
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadThinDensity
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledEdge
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassLowIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgePrices
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! Directional bounds for the mass and both removal Grams at a common point. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private installed_mass_deriv_integral from QG.Scalar.Laboratory.Newton.Flow.NewtonMassLowIntegral
open private positionBump_compactSupport positionBump_abs_le_one edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Price the derivative at zero of a physical test curve. -/
def BroadThinSlope (P : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt f d 0 ∧ |d| ≤ P

theorem BroadThinSlope.mono {P Q : ℝ} {f : ℝ → ℝ} (h : BroadThinSlope P f) (hp : P ≤ Q) :
    BroadThinSlope Q f := by
  obtain ⟨d,hd,hb⟩ := h
  exact ⟨d,hd,hb.trans hp⟩

/-- The two value bounds enter the derivative of the slack gate. -/
structure BroadThinRaw (B P : ℝ) (w : ℝ → ℝ × ℝ × ℝ) : Prop where
  mass : BroadThinSlope P (fun t => (w t).1)
  unit : |(w 0).2.1| ≤ B
  unitSlope : BroadThinSlope P (fun t => (w t).2.1)
  reserve : |(w 0).2.2| ≤ B
  reserveSlope : BroadThinSlope P (fun t => (w t).2.2)

/-- The coefficients are uniform over both copies, stages and reserve
weights. The support of the test may be any finite measurable set. -/
theorem broad_thin_edge (c : Constants) :
    ∃ r B C : ℝ, 0 < r ∧ 0 < B ∧ 0 < C ∧ ∀ {j : ℕ} (hj : 3 ≤ j) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ), 1 ≤ b → 1 ≤ ℓ →
    ∀ {a q : ℝ}, 1 ≤ q → 0 ≤ trialOrderedStageBeta a j → trialOrderedStageBeta a j ≤ r →
    ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
    ∀ {y v : Amp}, X 2 y → ‖newtonPoint y‖ ≤ r → X 2 v → (∀ k ∉ S, v k = 0) →
    ∀ {z : ℝ → ↥freeSpace}, z 0 = newtonPoint y → HasDerivAt z (newtonPoint v) 0 →
      BroadThinRaw B (C * (ℓ * Real.sqrt ℓ) * Real.sqrt (volume.real S) * normAmp v)
        (fun t => newtonPhysicalEdge c a hj hb hbj hℓ (z t) q) := by
  obtain ⟨t,D,ht,hD,hDens⟩ := broad_thin_density c
  obtain ⟨r,_,hr,hr₁,_,hEdge⟩ := newton_scaled_edge c ht
  obtain ⟨K,hK,hCenter⟩ := broad_thin_center
  obtain ⟨B,hB,hGram⟩ := newton_edge_weighted_price
  refine ⟨min r t,B,K*D,lt_min hr ht,hB,mul_pos hK hD,?_⟩
  intro j hj b ℓ hb hbj hℓ hb₁ hℓ₁ a q hq hβ hβr S hS hVol y v hy hY hv hs z hz hd
  let F := trialProfiles
  let L := newtonEdgeOperators c F j hj hq ℓ hℓ
  let β := trialOrderedStageBeta a j
  let x := newtonPoint y
  let u := newtonPoint v
  let Z := fun b => L.localize b x
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  obtain ⟨hx,hZ,hMass,hG⟩ := hEdge F j hj hq ℓ hℓ hℓ₁ hy (hY.trans (min_le_left _ _))
  have hDen (b : Space3) := hDens (Z b) (hZ b).2 (hZ b).1
  let P := K*D*(ℓ * Real.sqrt ℓ)*Real.sqrt (volume.real S)*normAmp v
  have hTest := hCenter hS hVol L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ hx hv hs hD.le
  have hPrice {f : ↥freeSpace → ℝ} (hf : DifferentiableAt ℝ f x)
      (hp : |fderiv ℝ f x u| ≤ P) : BroadThinSlope P (fun s => f (z s)) := by
    refine ⟨_,?_,hp⟩
    have h : HasFDerivAt f (fderiv ℝ f x) (z 0) := by rw [hz]; exact hf.hasFDerivAt
    exact h.comp_hasDerivAt_of_eq 0 hd rfl
  have hTaylor : BroadThinSlope P (fun s => trialEinsteinCenterMass L c (j^4-2) β (z s)) := by
    apply hPrice ((newton_mass_increments c F j hj hq ℓ hℓ hℓ₁ β).analyticAt (j^4-2) x).differentiableAt
    rw [installed_mass_deriv_integral L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁]
    exact hTest _ (fun b => trialEinsteinDensityGradient c (j^4-2) β (Z b))
      (hMass hβ (hβr.trans (min_le_left _ _))).1.continuous.measurable
      (fun b => (hDen b).1 _ hβ (hβr.trans (min_le_right _ _)))
  have hRemoval {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
      (hM : M ≤ 1) :
      |newtonCenterGram L hw hwC (z 0)| ≤ B ∧
      BroadThinSlope P (fun s => newtonCenterGram L hw hwC (z s)) := by
    obtain ⟨h₀,⟨g,hg,_⟩,_⟩ := hGram c F j hj hq ℓ hℓ hℓ₁ hw hwC x
      (hY.trans ((min_le_left _ _).trans hr₁))
    rw [hz]
    refine ⟨h₀.trans ?_,hPrice hg.differentiableAt ?_⟩
    · rw [one_pow,mul_one]
      exact mul_le_of_le_one_right hB.le hM
    · rw [(newtonCenterGram_fderiv_integrals L hw hwC (trialPositionBump_contDiff 2)
        positionBump_compactSupport positionBump_abs_le_one hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ x u u).1]
      have price := hTest _ (fun b => newtonGramDensityGradient hw hwC (Z b))
        (hG hw hwC).1.continuous.measurable (fun b => by
          obtain ⟨hv,hg⟩ := (hDen b).2 hw hwC
          have hDM := mul_le_of_le_one_right hD.le hM
          exact ⟨hv.trans (mul_le_mul_of_nonneg_right hDM (norm_nonneg _)),hg.trans hDM⟩)
      simpa only [newtonCenterGramDeriv_apply,centerPair_apply] using price
  obtain ⟨h₁,d₁⟩ := hRemoval (w := fun _ => 1) measurable_const (fun _ => abs_one.le) le_rfl
  obtain ⟨h₂,d₂⟩ := hRemoval
    ((trialReserveWeight_measurable j b).comp (trialOmega_continuous (c := c)).measurable)
    (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hbj (omega c 1 k)).1).trans_le
      (trialReserveWeight_bound hj hb hbj (omega c 1 k)).2) (inv_le_one_of_one_le₀ hb₁)
  simp only [newtonPhysicalEdge,dite_eq_left hq]
  exact ⟨hTaylor,h₁,d₁,h₂,d₂⟩

end QG.Scalar.Dynamics.Radiation
