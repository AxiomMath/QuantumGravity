import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerInverse
import QG.Scalar.Scattering.RegisteredLowIdentity

/-! Homogeneous energy graph control when a particle map follows the radial map. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering.RadialRegistration

open ScalarModel Recognition Fields QG.Spectral Canonical
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

/-- A single fixed low interval works for all homogeneous orders.
No count cutoff is needed for this graph estimate. -/
def HomogeneousCarry {c : Constants} (x : Realized c) (d : ℝ) (U : Unitary x.H x.H) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C ≥ (0 : ℝ), ∀ {u w : x.H.E}, boundedEnergy x d u →
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w →
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (U u) z ∧ ‖z‖ ≤ C * ‖w‖

/-- A particle map fixing energy at most one preserves the homogeneous radial
estimate on inputs capped by one. Shifted graph control pays for the particle
map on the higher-energy part of the intermediate vector. -/
private theorem homogeneous_after_particle {c : Constants} {x : Realized c}
    (U V : Unitary x.H x.H) (hU : ∀ v, boundedEnergy x 1 v → U v = v)
    (hGraph : GraphControl x.F.energy U) {d : ℝ} (hd : d ≤ 1)
    (hV : HomogeneousCarry x d V) : HomogeneousCarry x d (V.trans U) := by
  let E := x.F.energy
  have hE : E.nonnegative := fockEnergy_nonnegative x.F
  have normHomogeneous (p : ℝ) {e : ℝ} (he : 0 ≤ e) : ‖radialFockEnergySymbol 0 p e‖ = e ^ p := by
    simp only [radialFockEnergySymbol, zero_add, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he _)]
  have normShifted (p : ℝ) {e : ℝ} (he : 0 ≤ e) : ‖powerSymbol p e‖ = (1 + e) ^ p := by
    simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he) _)]
  intro q hq
  obtain ⟨ℓ, B, hℓ, hB, hCarry⟩ := hGraph q hq.le
  let r := max q ℓ
  have hqr : q ≤ r := le_max_left _ _
  have hℓr : ℓ ≤ r := le_max_right _ _
  obtain ⟨Cq, hCq, hVq⟩ := hV q hq
  obtain ⟨Cr, hCr, hVr⟩ := hV r (hq.trans_le hqr)
  refine ⟨Cq + B * ((2 : ℝ) ^ ℓ * Cr), by positivity, ?_⟩
  intro u w hu hw
  have huCap : E.P (Iic d) u = u := hu
  have huLaw : ∀ᵐ e ∂E.law u, e ≤ 1 := by
    have h := ae_restrict_mem (μ := E.law u) (measurableSet_Iic (a := d))
    rw [← projLaw E measurableSet_Iic, huCap] at h
    exact h.mono fun e he => (show e ≤ d from he).trans hd
  obtain ⟨wr, hwr, hwrNorm⟩ := graphOfDomination (radialFockEnergySymbol_measurable 0 r)
    (radialFockEnergySymbol_measurable 0 q) hw zero_le_one (by
      filter_upwards [positiveAE hE u, huLaw] with e he heCap
      rw [normHomogeneous r he, normHomogeneous q he, one_mul]
      exact Real.rpow_le_rpow_of_exponent_ge' he heCap hq.le hqr)
  obtain ⟨yq, hyq, hyqNorm⟩ := hVq hu hw
  obtain ⟨yr, hyr, hyrNorm⟩ := hVr hu hwr
  let low := E.P (Iic 1) (V u)
  let high := E.P (Ioi 1) (V u)
  have hLowCap : boundedEnergy x 1 low := by
    change E.P (Iic 1) (E.P (Iic 1) (V u)) = E.P (Iic 1) (V u)
    exact DFunLike.congr_fun ((E.inter _ _ measurableSet_Iic measurableSet_Iic).symm.trans
      (by rw [inter_self])) (V u)
  have hLow : Graph (E.mult (radialFockEnergySymbol 0 q)) (U low) (E.P (Iic 1) yq) := by
    rw [hU low hLowCap]
    have h := boundedPreserves (radialFockEnergySymbol_measurable 0 q)
      (indBB (measurableSet_Iic (a := (1 : ℝ)))) hyq
    rwa [boundedInd E measurableSet_Iic] at h
  have hHigh : Graph (E.mult (radialFockEnergySymbol 0 r)) high (E.P (Ioi 1) yr) := by
    have h := boundedPreserves (radialFockEnergySymbol_measurable 0 r)
      (indBB (measurableSet_Ioi (a := (1 : ℝ)))) hyr
    rwa [boundedInd E measurableSet_Ioi] at h
  have hHighLaw : ∀ᵐ e ∂E.law high, 1 < e := by
    change ∀ᵐ e ∂E.law (E.P (Ioi 1) (V u)), e ∈ Ioi (1 : ℝ)
    rw [projLaw E measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  obtain ⟨z, hz, hzNorm⟩ := graphOfDomination (powerMeas ℓ)
    (radialFockEnergySymbol_measurable 0 r) hHigh (by positivity : 0 ≤ (2 : ℝ) ^ ℓ) (by
      filter_upwards [hHighLaw] with e he
      have he₀ : 0 ≤ e := zero_le_one.trans he.le
      rw [normShifted ℓ he₀, normHomogeneous r he₀]
      calc
        (1 + e) ^ ℓ ≤ (2 * e) ^ ℓ := Real.rpow_le_rpow (by positivity) (by linarith) hℓ
        _ = (2 : ℝ) ^ ℓ * e ^ ℓ := Real.mul_rpow (by norm_num) he₀
        _ ≤ (2 : ℝ) ^ ℓ * e ^ r := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le he.le hℓr) (by positivity))
  change Graph (E.power ℓ) high z at hz
  obtain ⟨y, hy, hyNorm⟩ := hCarry ⟨high, hz.choose⟩
  rw [graphValue hz _] at hyNorm
  obtain ⟨b, hb, hbNorm⟩ := graphOfDomination (radialFockEnergySymbol_measurable 0 q)
    (powerMeas q) hy zero_le_one (by
      filter_upwards [positiveAE hE (U high)] with e he
      rw [normHomogeneous q he, normShifted q he, one_mul]
      exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) hq.le)
  have hLowNorm : ‖E.P (Iic 1) yq‖ ≤ Cq * ‖w‖ :=
    ((fromSpectral E).toEvents.contract measurableSet_Iic yq).trans hyqNorm
  have hHighNorm : ‖b‖ ≤ (B * ((2 : ℝ) ^ ℓ * Cr)) * ‖w‖ := by
    have hProjNorm := (fromSpectral E).toEvents.contract (measurableSet_Ioi (a := (1 : ℝ))) yr
    calc
      ‖b‖ ≤ ‖y‖ := by simpa only [one_mul] using hbNorm
      _ ≤ B * ‖z‖ := hyNorm
      _ ≤ B * ((2 : ℝ) ^ ℓ * ‖E.P (Ioi 1) yr‖) := mul_le_mul_of_nonneg_left hzNorm hB.le
      _ ≤ B * ((2 : ℝ) ^ ℓ * (Cr * ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (hProjNorm.trans (hyrNorm.trans (mul_le_mul_of_nonneg_left
              (by simpa only [one_mul] using hwrNorm) hCr))) (by positivity)) hB.le
      _ = _ := by ring
  have hSum : U low + U high = U (V u) := by
    rw [← map_add]
    exact congrArg U (rareReturn_spectral_compl E 1 (V u))
  refine ⟨E.P (Iic 1) yq + b, ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, ← hSum]
    exact graphMem.mpr ((E.mult (radialFockEnergySymbol 0 q)).graph.add_mem
      (graphMem.mp hLow) (graphMem.mp hb))
  · exact ((norm_add_le _ _).trans (add_le_add hLowNorm hHighNorm)).trans_eq (by ring)

open private rareReturn_cutoff_sup rareReturn_full_collision_band_count
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
open private installedCollision_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}

/-- Both signs of the spectral comparison below the same mesh edge.
On the inverse arm the particle is applied after the full inverse
radial map, including its high-energy part. -/
theorem Calibrated.homogeneous (h : Calibrated p A f W start)
    (ha : Assigned x f) (hf : FactorBounds f) (R : RadialProduct.Data p A f)
    (hp : LowerClockPrescription R.low) {d : ℝ} (hd : d ≤ 1) (hm : d < c.mass * R.M.B) :
    HomogeneousCarry x d x.energyMap ∧ HomogeneousCarry x d x.energyMap.symm := by
  obtain ⟨G⟩ := hp.gated
  have hB := R.low.shifts.small.1
  obtain ⟨M, hM, hPrice⟩ := rareReturn_full_collision_band_count h.core (c.mass * R.M.B)
  obtain ⟨D, hD, hCut⟩ := rareReturn_cutoff_sup R.ϑ
  have hK := installedCollision_operator_eq h.core h.generator
  have hPrice' (n : ℕ) (u : collisionCoreSubmodule x) y
      (he : boundedEnergy x (c.mass * R.M.B) u) (hn : finiteCount x n u)
      (hy : Graph x.K.operator u y) : ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖ :=
    hPrice n u y he hn (hK ▸ hy)
  have hscreen := occupationRadialCarrier_restScreen x R.ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))
  have hfix (v : x.H.E) (hv : boundedEnergy x 1 v) :=
    h.fixed v (Or.inr (Or.inl hv))
  rw [ha.1]
  constructor
  · intro q hq
    obtain ⟨C,hC,hforward⟩ := rareReturn_reached_radial_carry_homogeneous R G
      h.core.ratio_eq h.core.mark_radius hp.rows h.generator hscreen hB hp.half hp.shifts
      hD hCut hM hq hPrice'
    refine ⟨C,hC,?_⟩
    intro u w hu hw
    rw [LinearIsometryEquiv.trans_apply, (hfix u (boundedEnergy_mono hd hu)).2]
    exact hforward (rareReturn_closingSurrounding_lower_projection hm hu) hw
  · change HomogeneousCarry x d (f.radial.symm.trans f.particle)
    apply homogeneous_after_particle f.particle f.radial.symm (fun v hv => (hfix v hv).1)
      (hf f.particle (by simp)).1 hd
    intro q hq
    obtain ⟨C,hC,hinverse⟩ := rareReturn_closing_radial_inverse_homogeneous R G
      h.core.ratio_eq h.core.mark_radius hp.rows h.generator hscreen hB hp.half hp.shifts
      hD hCut hM hq.le hPrice'
    exact ⟨C,hC,fun hu hw =>
      hinverse (rareReturn_closingSurrounding_lower_projection hm hu) hw⟩

end QG.Scalar.Scattering.RadialRegistration
