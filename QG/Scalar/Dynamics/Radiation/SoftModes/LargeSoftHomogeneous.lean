import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreScale
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareRegistered
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback

/-! Uniform comoving propagation of the installed signed radial clock. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Scattering Canonical LogMass RadialGroup
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private scaling_homogeneous_power
  from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreScale

variable {c : Constants} {x : Realized c}

/-- A common homogeneous graph price on the full physical energy axis. -/
theorem softHomogeneous_lab (U : Unitary x.H x.H) {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hHom : ClosingListHomogeneous (x := x) U d)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy U univ p p) :
    ∃ K ≥ (0 : ℝ), ∀ {v w : x.H.E},
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) v w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) (U v) z ∧
        ‖z‖ ≤ K * ‖w‖ := by
  let E := x.F.energy
  let g := radialFockEnergySymbol 0 p
  have hg : Measurable g := radialFockEnergySymbol_measurable 0 p
  obtain ⟨C, hC, hLow⟩ := hHom p hp
  obtain ⟨M, hM, hHigh⟩ := hOrder
  let A := (1 + d⁻¹)^p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C + M*A, by positivity, ?_⟩
  intro v w hw
  let lo := E.P (Iic d) v
  let hi := E.P (Ioi d) v
  have hlo : boundedEnergy x d lo := by
    change (E.P (Iic d) * E.P (Iic d)) v = lo
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨a, ha, haN⟩ := hLow hlo (projectionGraph measurableSet_Iic hg hw)
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (powerMeas p) hg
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
  obtain ⟨q, hq, hqN⟩ := hHigh hi (mem_univ _) y hy
  obtain ⟨b, hb, hbN⟩ := graphOfDomination hg (powerMeas p) hq zero_le_one
    ((positiveAE (freeOrbit x.F c.quantum).positive _).mono fun e he => by
      simp only [g, powerSymbol, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he p),
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he) p), one_mul]
      exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) hp)
  have hab : Graph (E.mult g) (U lo + U hi) (a+b) :=
    graphMem.mpr ((E.mult g).graph.add_mem (graphMem.mp ha) (graphMem.mp hb))
  rw [← map_add, show lo + hi = v from rareReturn_spectral_compl E d v] at hab
  have haN' : ‖a‖ ≤ C * ‖w‖ := haN.trans
    (mul_le_mul_of_nonneg_left (response_projection_contract E measurableSet_Iic w) hC)
  have hbN' : ‖b‖ ≤ (M*A) * ‖w‖ := by
    rw [mul_assoc]
    exact (by simpa only [one_mul] using hbN : ‖b‖ ≤ ‖q‖).trans
      (hqN.trans (mul_le_mul_of_nonneg_left
        (hyN.trans (mul_le_mul_of_nonneg_left
          (response_projection_contract E measurableSet_Ioi w) hA)) hM))
  exact ⟨a+b, hab, ((norm_add_le _ _).trans (add_le_add haN' hbN')).trans_eq
    (add_mul C (M*A) ‖w‖).symm⟩

/-- The same shifted graph order propagates through the dilation conjugate for every positive scale. -/
theorem softHomogeneous_scaled (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hHom : ClosingListHomogeneous (x := x) U d)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy U univ p p) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {v w : x.H.E},
      Graph (x.F.energy.power p) v w →
      x.F.energy.graphBound p ((S.scaling L).symm (U (S.scaling L v))) (K * ‖w‖) := by
  obtain ⟨A, hA, hLab⟩ := softHomogeneous_lab U hd hp hHom hOrder
  refine ⟨2^p * (1+A), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hp)
      (le_add_of_nonneg_right hA)
  intro L hL v w hw
  obtain ⟨y, hy, hyN⟩ := scaling_homogeneous_power S hF hL hp hw
  obtain ⟨z, hz, hzN⟩ := hLab hy
  obtain ⟨v₀, hv₀, hv₀N⟩ := powerMono (freeOrbit x.F c.quantum).positive hp hw
  have hv : ‖v‖ ≤ ‖w‖ := by rwa [← (powerZero _ _ _).mp hv₀] at hv₀N
  rw [hF] at hz ⊢
  obtain ⟨q, hq, hqN⟩ := rareReturn_radial_comoving_of_homogeneous c S hL hp hz
  refine ⟨q, hq, hqN.trans ?_⟩
  simp only [LinearIsometryEquiv.norm_map]
  rw [mul_assoc, add_mul, one_mul]
  apply mul_le_mul_of_nonneg_left (add_le_add hv ?_) (by positivity)
  calc
    L^p * ‖z‖ ≤ L^p * (A * ((L^p)⁻¹ * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (hzN.trans (mul_le_mul_of_nonneg_left hyN hA)) (by positivity)
    _ = A * ((L^p * (L^p)⁻¹) * ‖w‖) := by ring
    _ = A * ‖w‖ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hL p).ne', one_mul]

/-- The two radial orientations and their signed free conjugate have simultaneous, uniform prices. -/
theorem softHomogeneous_radial_clock (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Factors x} {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d)
    (hOrders : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ p p ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ p p) :
    ∃ K ≥ (1 : ℝ), ∃ K' ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {v w : x.H.E},
      Graph (x.F.energy.power p) v w →
      let W := S.scaling L
      x.F.energy.graphBound p (W.symm (f.radial (W v))) (K * ‖w‖) ∧
      x.F.energy.graphBound p (W.symm (f.radial.symm (W v))) (K' * ‖w‖) ∧
      ∀ T : ℝ, x.F.energy.graphBound p
        (W.symm (f.radial.symm (x.F.free (L*T) (f.radial (W v))))) (K' * K * ‖w‖) := by
  obtain ⟨K, hK, hForward⟩ := softHomogeneous_scaled S hF f.radial hd hp hRadial hOrders.1
  obtain ⟨K', hK', hInverse⟩ := softHomogeneous_scaled S hF f.radial.symm hd hp hRadialInv hOrders.2
  refine ⟨K, hK, K', hK', ?_⟩
  intro L hL v w hw W
  have hFwd := hForward hL hw
  refine ⟨hFwd, hInverse hL hw, fun T => ?_⟩
  let u := W.symm (f.radial (W v))
  obtain ⟨y, hy, hyN⟩ := hFwd
  have hy' : Graph (x.F.energy.power p) u y := hy
  obtain ⟨hz, hzN⟩ := response_free_energyGraph p T hy'
  obtain ⟨z, hz', hz'N⟩ := hInverse hL hz
  have hCov : x.F.free (L*T) (W u) = W (x.F.free T u) := by
    rw [hF]
    exact S.free_scaling c.quantum hL T u
  have hVec : W u = f.radial (W v) := W.apply_symm_apply _
  rw [← hVec, hCov]
  exact ⟨z, hz', hz'N.trans (by
    rw [hzN, mul_assoc]
    exact mul_le_mul_of_nonneg_left hyN (zero_le_one.trans hK'))⟩

/-- The installed lower radial prescription supplies both homogeneous prices on one physical interval. -/
theorem softHomogeneous_registered_radial_clock (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {pack : Packets x} {A : CollisionData} {f : Factors x}
    (h : FullCollisionCoreBounds pack A) (g : GeneratorLaw pack A true)
    (R : RadialProduct.Data pack A f) (hPrescription : LowerClockPrescription R.low)
    {p : ℝ} (hp : 0 ≤ p)
    (hOrders : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ p p ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ p p) :
    ∃ K ≥ (1 : ℝ), ∃ K' ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {v w : x.H.E},
      Graph (x.F.energy.power p) v w →
      let W := S.scaling L
      x.F.energy.graphBound p (W.symm (f.radial (W v))) (K * ‖w‖) ∧
      x.F.energy.graphBound p (W.symm (f.radial.symm (W v))) (K' * ‖w‖) ∧
      ∀ T : ℝ, x.F.energy.graphBound p
        (W.symm (f.radial.symm (x.F.free (L*T) (f.radial (W v))))) (K' * K * ‖w‖) := by
  obtain ⟨d, hd, hRadial, hRadialInv⟩ := closingList_registered_radial_homogeneous h g R hPrescription
  exact softHomogeneous_radial_clock S hF hd hp hRadial hRadialInv hOrders

end QG.Scalar.Dynamics.Radiation
