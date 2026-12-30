import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareRegistered
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftedCharge

/-! The middle part of the small-clock RMS estimate needs a homogeneous
first graph, including a gain of one inverse dilation factor. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Scattering
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private closing_scaled_multiplier from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy

variable {c : Constants} {x : Realized c}

/-- Upgrade the inhomogeneous first order by using the registered lower
action on an interval and the original graph above that interval. -/
theorem trueEnergy_homogeneous {f : Factors x} (hAssigned : Assigned x f)
    (hEnergy : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ 1 1)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d) :
    ∃ K ≥ (0:ℝ), ∀ {v z}, Graph x.F.energy.operator v z →
      ∃ y, Graph x.D.energy.operator v y ∧ ‖y‖ ≤ K*‖z‖ := by
  obtain ⟨C,hC,hLow⟩ := hRadial 1 zero_le_one
  obtain ⟨M,hM,hHigh⟩ := hEnergy
  have hs : radialFockEnergySymbol 0 1 = freq := by
    funext e
    simp [radialFockEnergySymbol, freq]
  rw [hs] at hLow
  let E := x.F.energy
  let δ := min a d
  have hδ : 0 < δ := lt_min ha hd
  let R := 1+δ⁻¹
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨C+M*R, by positivity, ?_⟩
  intro v z hz
  let lo := E.P (Iic δ) v
  let hi := E.P (Ioi δ) v
  have hlo : boundedEnergy x δ lo := by
    change (E.P (Iic δ) * E.P (Iic δ)) v = lo
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hlo' : x.energyMap lo = f.radial lo := by
    rw [hAssigned.1, LinearIsometryEquiv.trans_apply,
      hParticle lo (boundedEnergy_mono (min_le_left a d) hlo)]
  obtain ⟨y,hy,hyn⟩ := hLow (boundedEnergy_mono (min_le_right a d) hlo)
    (projectionGraph measurableSet_Iic freqMeas hz)
  rw [← hlo'] at hy
  have hyN := hyn.trans (mul_le_mul_of_nonneg_left
    (response_projection_contract E measurableSet_Iic z) hC)
  have hh : Graph E.operator hi (E.P (Ioi δ) z) := projectionGraph measurableSet_Ioi freqMeas hz
  obtain ⟨p,hp,hpn⟩ := graphOfDomination (powerMeas 1) freqMeas hh hR (by
    filter_upwards [response_projection_supported E (measurableSet_Ioi (a := δ)) v] with e he
    have he₀ : δ < e := he
    simp only [powerSymbol, Real.rpow_one, freq, Complex.norm_real,
      Real.norm_of_nonneg (hδ.trans he₀).le, Real.norm_of_nonneg (by linarith : 0 ≤ 1+e)]
    have hRatio : 1 ≤ δ⁻¹*e := by rw [inv_mul_eq_div, one_le_div hδ]; exact he₀.le
    dsimp only [R]
    linarith)
  obtain ⟨w,hw,hwn⟩ := hHigh hi (mem_univ _) p hp
  obtain ⟨u,hu,hun⟩ := graphOfDomination freqMeas (powerMeas 1) hw zero_le_one
    ((positiveAE (freeOrbit x.F c.quantum).positive _).mono fun e he => by
      simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg he,
        Real.norm_of_nonneg (add_nonneg zero_le_one he), one_mul]
      exact le_add_of_nonneg_left zero_le_one)
  rw [one_mul] at hun
  have hpn' := hpn.trans (mul_le_mul_of_nonneg_left
    (response_projection_contract E measurableSet_Ioi z) hR)
  have huN := hun.trans (hwn.trans (mul_le_mul_of_nonneg_left hpn' hM))
  have hGraph : Graph E.operator (x.energyMap lo + x.energyMap hi) (y+u) :=
    graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hy) (graphMem.mp hu))
  rw [← map_add, show lo + hi = v from rareReturn_spectral_compl E δ v] at hGraph
  refine ⟨x.energyMap.symm (y+u), (transportGraph (sharpReturn_energy_transport x)
    freqMeas _ _).mpr ?_, ?_⟩
  · rwa [LinearIsometryEquiv.apply_symm_apply]
  · rw [LinearIsometryEquiv.norm_map]
    exact (norm_add_le _ _).trans ((add_le_add hyN huN).trans_eq (by ring))

/-- From the comoving graph of an actual column to its true unscaled charge. -/
theorem centeredCharge_of_comoving_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {K : ℝ} (hK : 0 ≤ K) (hEnergy : ∀ {v z}, Graph x.F.energy.operator v z →
      ∃ y, Graph x.D.energy.operator v y ∧ ‖y‖ ≤ K*‖z‖)
    {l : ℝ} (hl : 0 < l) {v : x.H.E} {B : ℝ}
    (hGraph : x.F.energy.graphBound 1 ((x.F.scaling l).symm v) B) (C : Four) :
    CenteredChargeBound x C v (K*(l⁻¹*B) + ‖C‖*‖v‖) := by
  let g (e : ℝ) := freq (e/l)
  have hg : Measurable g := freqMeas.comp (by fun_prop)
  obtain ⟨p,hp,hpn⟩ := hGraph
  obtain ⟨z,hz,hzn⟩ := graphOfDomination hg (powerMeas 1) hp (inv_nonneg.mpr hl.le)
    ((positiveAE (freeOrbit x.F c.quantum).positive _).mono fun e he => by
      simp only [g, freq, powerSymbol, Real.rpow_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg he hl.le), Real.norm_of_nonneg (add_nonneg zero_le_one he)]
      rw [← inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hOriginal : Graph x.F.energy.operator v (x.F.scaling l z) := by
    rw [hF] at hz ⊢
    have h := closing_scaled_multiplier c S hl hg hz
    have hEq : (fun e => g (l*e)) = freq := by
      funext e
      dsimp only [g]
      rw [mul_comm l e, mul_div_cancel_right₀ _ hl.ne']
    rw [hEq, show (S.fock c.hbar).scaling l = S.scaling l from rfl,
      LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨y,hy,hyn⟩ := hEnergy hOriginal
  rw [LinearIsometryEquiv.norm_map] at hyn
  exact (CenteredChargeBound.of_energy hy).mono (add_le_add
    (hyn.trans (mul_le_mul_of_nonneg_left
      (hzn.trans (mul_le_mul_of_nonneg_left hpn (by positivity))) hK)) le_rfl)

end QG.Scalar.Dynamics.Radiation
