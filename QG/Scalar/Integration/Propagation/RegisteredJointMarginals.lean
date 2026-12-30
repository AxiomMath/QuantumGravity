import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentJointGraph

/-! The two marginal power graphs from the same joint multiplier. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.JointOrders

open ScalarModel Boson Recognition QG.Spectral
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} {S : Sectors H} {h : ℝ}

/-- Use the uncut number multiplier, even on sectors of arbitrarily
small individual energy. -/
theorem marginals (hh : 0 < h) {p : ℝ} (hp : 0 ≤ p)
    {v z : H.E} (hz : Graph ((S.jointEnergy h 1).power p) v z) :
    (S.fock h).number.graphBound p v ‖z‖ ∧ (S.fock h).energy.graphBound p v ‖z‖ := by
  let A := registrationShell h hh.le
  let j (a : RegistrationShell) := powerSymbol p (a.1.1 + a.1.2)
  let e (a : RegistrationShell) := powerSymbol p a.1.1
  let n (a : RegistrationShell) := powerSymbol p a.1.2
  have hj : Measurable j := (powerMeas p).comp (by fun_prop)
  have he : Measurable e := (powerMeas p).comp (by fun_prop)
  have hn : Measurable n := (powerMeas p).comp (by fun_prop)
  have hJ : Graph ((A.spectral S).mult j) v z := by
    apply (A.spectral_graph S hj v z).mpr
    intro m
    have hw := ((shellEnergy h 1).spectral_graph S (powerMeas p) v z).mp hz m
    simpa only [A, j, registrationShell, shellEnergy_value, mul_one] using hw
  have dom (a : RegistrationShell) {s : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a.1.1 + a.1.2) :
      ‖powerSymbol p s‖ ≤ 1 * ‖j a‖ := by
    have ha := add_nonneg a.2.1 a.2.2
    simp only [j, one_mul, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+s) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+(a.1.1+a.1.2)) _)]
    exact Real.rpow_le_rpow (by positivity) (add_le_add_right hsa _) hp
  obtain ⟨u, hu, hub⟩ := graphOfDomination hn hj hJ zero_le_one
    (ae_of_all _ fun a => dom a a.2.2 (le_add_of_nonneg_left a.2.1))
  obtain ⟨w, hw, hwb⟩ := graphOfDomination he hj hJ zero_le_one
    (ae_of_all _ fun a => dom a a.2.1 (le_add_of_nonneg_right a.2.2))
  exact ⟨⟨u, (S.number_graph (powerMeas p) v u).mpr ((A.spectral_graph S hn v u).mp hu),
    hub.trans_eq (one_mul _)⟩, ⟨w, (S.energy_graph (powerMeas p) v w).mpr
    ((A.spectral_graph S he v w).mp hw), hwb.trans_eq (one_mul _)⟩⟩

end QG.Scalar.Integration.JointOrders
