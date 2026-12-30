import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

/-! Same-order free-energy restoration under the installed particle calibration. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Scattering
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private closing_scaled_multiplier from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy

variable {c : Constants} {x : Realized c}

private theorem particle_homogeneous_power {f : Factors x} {d p : ℝ}
    (hd : 0 < d) (hp : 0 ≤ p)
    (hFix : ∀ v, boundedEnergy x d v → f.particle v = v)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ p p) :
    ∃ K ≥ (0 : ℝ), ∀ {v w}, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) v w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) (f.particle v) z ∧
        ‖z‖ ≤ K * ‖w‖ := by
  let E := x.F.energy
  let g := radialFockEnergySymbol 0 p
  have hg : Measurable g := radialFockEnergySymbol_measurable 0 p
  obtain ⟨M,hM,hOrder⟩ := hOrder
  let A := (1 + d⁻¹)^p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1 + M * A, by positivity, ?_⟩
  intro v w hw
  let lo := E.P (Iic d) v
  let hi := E.P (Ioi d) v
  have hlo : boundedEnergy x d lo := by
    change (E.P (Iic d) * E.P (Iic d)) v = lo
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨y,hy,hyN⟩ := graphOfDomination (powerMeas p) hg
    (projectionGraph measurableSet_Ioi hg hw) hA (by
      filter_upwards [response_projection_supported E (measurableSet_Ioi (a := d)) v] with e he
      have he' : d < e := he
      have he₀ := (hd.trans he').le
      simp only [g, powerSymbol, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he₀ p),
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he₀) p)]
      have hRatio : 1 ≤ d⁻¹*e := by
        rw [inv_mul_eq_div, one_le_div hd]
        exact he'.le
      dsimp only [A]
      rw [← Real.mul_rpow (show 0 ≤ 1+d⁻¹ by positivity) he₀]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp)
  obtain ⟨q,hq,hqN⟩ := hOrder hi (mem_univ _) y hy
  obtain ⟨z,hz,hzN⟩ := graphOfDomination hg (powerMeas p) hq zero_le_one
    ((positiveAE (freeOrbit x.F c.quantum).positive _).mono fun e he => by
      simp only [g, powerSymbol, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he p),
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he) p), one_mul]
      exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) hp)
  have hLo := projectionGraph (measurableSet_Iic (a := d)) hg hw
  have hGraph : Graph (E.mult g) (lo + f.particle hi) (E.P (Iic d) w + z) :=
    graphMem.mpr ((E.mult g).graph.add_mem (graphMem.mp hLo) (graphMem.mp hz))
  rw [← hFix lo hlo, ← map_add, show lo + hi = v from rareReturn_spectral_compl E d v]
    at hGraph
  refine ⟨_, hGraph, (norm_add_le _ _).trans ?_⟩
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add (response_projection_contract E measurableSet_Iic w)
    ((by simpa only [one_mul] using hzN : ‖z‖ ≤ ‖q‖).trans
      (hqN.trans (mul_le_mul_of_nonneg_left
        (hyN.trans (mul_le_mul_of_nonneg_left
          (response_projection_contract E measurableSet_Ioi w) hA)) hM)))

private theorem scaling_homogeneous_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) {v w : x.H.E}
    (hw : Graph (x.F.energy.power p) v w) :
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) (S.scaling L v) z ∧
      ‖z‖ ≤ (L^p)⁻¹ * ‖w‖ := by
  have hScaled : Graph (x.F.energy.mult (fun e => powerSymbol p (L*e)))
      (S.scaling L v) (S.scaling L w) := by
    rw [hF] at hw ⊢
    exact closing_scaled_multiplier c S hL (powerMeas p) hw
  obtain ⟨z,hz,hzN⟩ := graphOfDomination (radialFockEnergySymbol_measurable 0 p)
    ((powerMeas p).comp (by fun_prop)) hScaled
    (show 0 ≤ (L^p)⁻¹ by positivity)
    ((positiveAE (freeOrbit x.F c.quantum).positive _).mono fun e he => by
      simp only [Function.comp_apply, powerSymbol, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he p),
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1+L*e by positivity) p)]
      apply (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hL p)).mpr
      rw [← Real.mul_rpow hL.le he]
      exact Real.rpow_le_rpow (mul_nonneg hL.le he) (le_add_of_nonneg_left zero_le_one) hp)
  exact ⟨z,hz,by simpa only [LinearIsometryEquiv.norm_map] using hzN⟩

/-- A fixed low-energy interval and a same-order particle bound give a
same-order comoving graph estimate uniformly over every positive dilation. -/
theorem largePhysicalRestore_particle (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Factors x} {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hFix : ∀ v, boundedEnergy x d v → f.particle v = v)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ p p) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {v w : x.H.E},
      Graph (x.F.energy.power p) v w →
      x.F.energy.graphBound p ((x.F.scaling L).symm (f.particle (S.scaling L v))) (K * ‖w‖) := by
  obtain ⟨A,hA,hHom⟩ := particle_homogeneous_power hd hp hFix hOrder
  refine ⟨2^p * (1+A), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hp)
      (le_add_of_nonneg_right hA)
  intro L hL v w hw
  obtain ⟨y,hy,hyN⟩ := scaling_homogeneous_power S hF hL hp hw
  obtain ⟨z,hz,hzN⟩ := hHom hy
  obtain ⟨v₀,hv₀,hv₀N⟩ := powerMono (freeOrbit x.F c.quantum).positive hp hw
  have hv : ‖v‖ ≤ ‖w‖ := by rwa [← (powerZero _ _ _).mp hv₀] at hv₀N
  rw [hF] at hz ⊢
  obtain ⟨q,hq,hqN⟩ := rareReturn_radial_comoving_of_homogeneous c S hL hp hz
  refine ⟨q,hq,hqN.trans ?_⟩
  simp only [LinearIsometryEquiv.norm_map]
  rw [mul_assoc, add_mul, one_mul]
  apply mul_le_mul_of_nonneg_left (add_le_add hv ?_) (by positivity)
  calc
    L^p * ‖z‖ ≤ L^p * (A * ‖y‖) := mul_le_mul_of_nonneg_left hzN (by positivity)
    _ ≤ L^p * (A * ((L^p)⁻¹ * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyN hA) (by positivity)
    _ = A * ((L^p * (L^p)⁻¹) * ‖w‖) := by ring
    _ = A * ‖w‖ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hL p).ne', one_mul]

end QG.Scalar.Dynamics.Radiation
