import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitGraph

/-! Physical dilation decreases the joint graph at every positive
integer order. The particle number is unchanged even on the soft tail. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Evaporation.TerminalLaunch

open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

set_option autoImplicit false
set_option maxHeartbeats 500000

/-- On the same laboratory shell, compare 1 + E + N with 1 + L E + N
after applying the exact dilation of the joint graph. -/
theorem scaling_graph {H : Hilbert} (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) {m : ℕ} {v z : H.E}
    (hv : Graph ((S.jointEnergy h 1).power m) v z) :
    (S.jointEnergy h 1).graphBound m (S.scaling L v) ‖z‖ := by
  let A := registrationShell h hh.le
  let V := S.scaling L
  let f (a : RegistrationShell) := powerSymbol m (a.1.1 + a.1.2)
  let g (a : RegistrationShell) := powerSymbol m (L * a.1.1 + a.1.2)
  have hf : Measurable f := (powerMeas m).comp (by fun_prop)
  have hg : Measurable g := (powerMeas m).comp (by fun_prop)
  have hV := (Fields.rareReturn_incident_joint_dilation S (zero_lt_one.trans_le hL) m v z).mpr hv
  have hE {n : ℕ} (k : Shell n) : (freeTotal (L*h) k).1 = L * (freeTotal h k).1 := by
    simp only [freeTotal_time, mul_assoc, Finset.mul_sum]
  have hG : Graph ((A.spectral S).mult g) (V v) (V z) := by
    apply (A.spectral_graph S hg _ _).mpr
    intro n
    have hw := ((shellEnergy (L*h) 1).spectral_graph S (powerMeas m) _ _).mp hV n
    simpa only [A, V, g, registrationShell, shellEnergy_value, hE, mul_one] using hw
  have hd (a : RegistrationShell) : ‖f a‖ ≤ 1 * ‖g a‖ := by
    rcases a with ⟨⟨e,n⟩,he,hn⟩
    have hl : 0 ≤ L := zero_le_one.trans hL
    simp only [f, g, one_mul, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+(e+n)) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+(L*e+n)) _)]
    exact Real.rpow_le_rpow (by positivity) (by gcongr; exact le_mul_of_one_le_left he hL)
      (Nat.cast_nonneg _)
  obtain ⟨w,hw,hwN⟩ := graphOfDomination hf hg hG zero_le_one (ae_of_all _ hd)
  refine ⟨w, ?_, by simpa only [one_mul, V, LinearIsometryEquiv.norm_map] using hwN⟩
  apply ((shellEnergy h 1).spectral_graph S (powerMeas m) _ _).mpr
  intro n
  simpa only [A, V, f, registrationShell, shellEnergy_value, mul_one] using
    (A.spectral_graph S hf _ _).mp hw n

end QG.Scalar.Evaporation.TerminalLaunch
