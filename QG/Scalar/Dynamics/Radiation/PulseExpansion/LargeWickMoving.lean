import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFinite
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractGraph
import Mathlib.Analysis.ODE.Gronwall

/-! The moving clipped weight on the signed finite colour orbit. -/

noncomputable section

open Set NormedSpace
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem movingWeight_gronwall {f : ℝ → H.E} {t C b : ℝ}
    (ht : |t| ≤ 1) (hb : 0 ≤ b)
    (hd : ∀ s ∈ uIcc 0 t, ∃ a, HasDerivAt f a s ∧ ‖a‖ ≤ C * (b + ‖f s‖)) :
    ‖f t‖ ≤ Real.exp C * (b + ‖f 0‖) := by
  let g (s : ℝ) := f (t*s)
  have hRange (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : t*s ∈ uIcc 0 t := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h]
      exact ⟨mul_nonneg h hs.1, mul_le_of_le_one_right h hs.2⟩
    · rw [uIcc_of_ge h]
      exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left hs.2 h,
        mul_nonpos_of_nonpos_of_nonneg h hs.1⟩
  have hDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ a, HasDerivAt g a s ∧ ‖a‖ ≤ C * ‖g s‖ + C * b := by
    obtain ⟨a, ha, hNorm⟩ := hd (t*s) (hRange s hs)
    refine ⟨t • a, ?_, ?_⟩
    · simpa only [g, Function.comp_def, mul_one] using ha.scomp s ((hasDerivAt_id' s).const_mul t)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans
        (hNorm.trans_eq (by change C * (b + ‖g s‖) = _; rw [mul_add, add_comm]))
  choose! a ha hNorm using hDeriv
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := (0 : ℝ)) (b := 1) (K := C) (δ := ‖g 0‖) (ε := C * b) (f := g) (f' := a)
    (fun s hs => (ha s hs).continuousAt.continuousWithinAt)
    (fun s hs => (ha s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl
    (fun s hs => hNorm s (Ico_subset_Icc_self hs)) 1 (by norm_num)
  simp only [g, mul_one, mul_zero, sub_zero] at h
  by_cases h0 : C = 0
  · rw [h0, Real.exp_zero, one_mul]
    simp only [h0, zero_mul, gronwallBound_K0, add_zero] at h
    exact h.trans (le_add_of_nonneg_left hb)
  · simp only [gronwallBound_of_K_ne_0 h0, mul_one, mul_div_cancel_left₀ _ h0] at h
    calc
      _ ≤ ‖f 0‖ * Real.exp C + b * (Real.exp C - 1) := h
      _ ≤ ‖f 0‖ * Real.exp C + b * Real.exp C :=
        add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hb) _
      _ = _ := by ring

/-- The simultaneous Stone commutator transports a bounded weight along the
actual displaced colour orbit on either signed interval. -/
theorem idealColourFinite_moving_clipped_bound (S : Sectors H) (c : Constants) {t : ℝ}
    (ht : |t| ≤ 1) (X : IdealColourFinitePath (-1/c.hbar) t)
    {A : Op H} (hA : IsSelfAdjoint A) {U : ℝ → Unitary H H}
    (hU : ∀ s v, U s v = exp ((((-1/c.hbar * s : ℝ) : ℂ) * Complex.I) • A) v)
    (hDomain : ∀ s ∈ uIcc 0 t, ∀ v ∈ (idealColourEnergyPower S c).domain,
      U s v ∈ (idealColourEnergyPower S c).domain)
    (hWeight : ∀ s ∈ uIcc 0 t, Amplitude (weightAmp (softConcentrationWeight c 255) (X.centre s)))
    (W : Op H) (hW : ∀ v ∈ (idealColourEnergyPower S c).domain, W v ∈ (idealColourEnergyPower S c).domain)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hComm : ∀ s ∈ uIcc 0 t, ∀ v ∈ (idealColourEnergyPower S c).domain,
      ∀ {Y : Spectrum H}, Stone Y (fun r => S.displacement (r • X.velocity s)) →
      ∀ {y yw : H.E}, Graph Y.operator v y → Graph Y.operator (W v) yw →
      let D := S.displacement (X.centre s)
      ‖W ((-1/c.hbar : ℝ) • D.symm (A (D v)) - y) -
        ((-1/c.hbar : ℝ) • D.symm (A (D (W v))) - yw)‖ ≤ C * (B * ‖v‖ + ‖W v‖))
    {v : H.E} (hv : v ∈ (idealColourEnergyPower S c).domain) :
    ‖W ((S.displacement (X.centre t)).symm (U t (S.displacement (X.centre 0) v)))‖ ≤
      Real.exp (4*C) * (B * ‖v‖ + ‖W v‖) := by
  let κ : ℝ := -1/c.hbar
  let D (s : ℝ) := S.displacement (X.centre s)
  let Z (s : ℝ) := (D s).symm (U s (D 0 v))
  let F (s : ℝ) := D s (W (Z s))
  let G (s : ℝ) := (U s).symm (F s)
  let drive (s : ℝ) (u : H.E) := κ • (D s).symm (A (D s u))
  have hStart : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hInput : D 0 v ∈ (idealColourEnergyPower S c).domain := by
    obtain ⟨_, _, hd⟩ := idealColourDisplacement_graph S c (X.amplitude 0) (hWeight 0 hStart) 1
    simpa only [D, one_smul] using (hd ⟨v, hv⟩).choose
  have hZ (s : ℝ) (hs : s ∈ uIcc 0 t) : Z s ∈ (idealColourEnergyPower S c).domain := by
    obtain ⟨_, _, hd⟩ := idealColourDisplacement_graph S c (X.amplitude s) (hWeight s hs) (-1)
    simpa only [Z, D, S.displacement_symm (X.amplitude s), neg_one_smul] using
      (hd ⟨U s (D 0 v), hDomain s hs _ hInput⟩).choose
  have hFirst (u : H.E) (hu : u ∈ (idealColourEnergyPower S c).domain) :
      ∃ a, Graph ((S.fock c.hbar).energy.power 1) u a := by
    apply graphExists.mp
    exact powerDomainAnti (S.energyScale c.quantum).nonnegative (by norm_num : (1 : ℝ) ≤ 253) hu
  obtain ⟨K, hK, hWave⟩ := boundedSelfAdjointSpectrum A hA
  have hSpec (s : ℝ) (u : H.E) : U s u = K.bounded (wave (κ*s)) u := by
    rw [hU, ← hWave]
    rfl
  have hκ : κ ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hOrbit (s : ℝ) (u : H.E) :
      HasDerivAt (fun r => U r u) (Complex.I • (κ • A (U s u))) s := by
    have hBase : Graph K.operator u (A u) := by rw [hK, everywhereGraph]
    obtain ⟨hProp, hDeriv⟩ := idealColour_orbit hκ hSpec hBase s
    rw [hK, everywhereGraph] at hProp
    simpa only [← hProp, smul_comm κ Complex.I] using hDeriv
  obtain ⟨_, _, hPrice⟩ := marked_ordinary_stone_graph_price S c.quantum
  have hNormG (s : ℝ) : ‖G s‖ = ‖W (Z s)‖ := by simp only [G, F, LinearIsometryEquiv.norm_map]
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ∃ a, HasDerivAt G a s ∧ ‖a‖ ≤ C * (B * ‖v‖ + ‖G s‖) := by
    obtain ⟨a, ha⟩ := hFirst _ (hZ s hs)
    obtain ⟨aw, haw⟩ := hFirst _ (hW _ (hZ s hs))
    obtain ⟨hg, hgw⟩ := X.velocity_amplitude s hs
    obtain ⟨Y, hY⟩ := ordinaryStone_exists S hg
    obtain ⟨y, hy, _⟩ := hPrice hg hgw hY ha
    obtain ⟨yw, hyw, _⟩ := hPrice hg hgw hY haw
    let phase := (pairAmp (X.centre s) (X.velocity s)).im
    let e := W (drive s (Z s) - y) - (drive s (W (Z s)) - yw)
    have hDCont (u : H.E) : ContinuousAt (fun r => D r u) s :=
      S.displacement_tendsto X.amplitude (X.amplitude s) (X.centre_derivative s hs).continuousAt.tendsto u
    have hFixed : HasDerivAt (fun r => D r (Z s)) (D s (Complex.I • (y + phase • Z s))) s := by
      simpa only [zero_add] using
        marked_moving_displacement_derivative S c.quantum X.amplitude X.weighted hg hgw
          (X.centre_derivative s hs) (X.weighted_derivative s hs) (hasDerivAt_const s (Z s)) ha hY hy
    have hDZ : D s (Z s) = U s (D 0 v) := (D s).apply_symm_apply _
    have hLift : D s (drive s (W (Z s))) = κ • A (F s) := by
      rw [show drive s (W (Z s)) = κ • (D s).symm (A (F s)) from rfl,
        map_real_smul (D s) (D s).continuous, LinearIsometryEquiv.apply_symm_apply]
    have hZD : HasDerivAt Z (Complex.I • (drive s (Z s) - (y + phase • Z s))) s := by
      have h := inverse_unitary_column_deriv (U := D) hDCont hFixed (hOrbit s (D 0 v))
      simpa only [drive, hDZ, map_sub, map_smul, map_real_smul (D s).symm (D s).symm.continuous,
        LinearIsometryEquiv.symm_apply_apply, smul_sub] using h
    have hWD := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hZD
    have hFD := marked_moving_displacement_derivative S c.quantum X.amplitude X.weighted hg hgw
      (X.centre_derivative s hs) (X.weighted_derivative s hs) hWD haw hY hyw
    have hF : HasDerivAt F (Complex.I • (κ • A (F s)) + D s (Complex.I • e)) s := by
      convert hFD using 1
      · rfl
      · change Complex.I • (κ • A (F s)) + D s (Complex.I • e) =
          D s (W (Complex.I • (drive s (Z s) - (y + phase • Z s))) +
            Complex.I • (yw + phase • W (Z s)))
        rw [← hLift, ← map_smul, ← map_add]
        congr 1
        simp only [e, map_smul, map_sub, map_add, map_real_smul W W.continuous, smul_sub, smul_add]
        abel
    have hG : HasDerivAt G ((U s).symm (D s (Complex.I • e))) s := by
      have h := inverse_unitary_column_deriv (U := U) (fun u => (hOrbit s u).continuousAt)
        (hOrbit s ((U s).symm (F s))) hF
      simpa only [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left] using h
    refine ⟨_, hG, ?_⟩
    have hNormZ : ‖Z s‖ = ‖v‖ := by simp only [Z, LinearIsometryEquiv.norm_map]
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul,
      hNormG s, ← hNormZ]
    exact hComm s hs _ (hZ s hs) hY hy hyw
  have hZero (u : H.E) : U 0 u = u := by rw [hSpec, mul_zero, waveZero, boundedOne]
  have hZ0 : Z 0 = v := by simp only [Z, hZero, LinearIsometryEquiv.symm_apply_apply]
  have h := movingWeight_gronwall ht (mul_nonneg hB (norm_nonneg v)) hDeriv
  simp only [hNormG, hZ0] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (add_nonneg (mul_nonneg hB (norm_nonneg v)) (norm_nonneg _)))

end QG.Scalar.Dynamics.Radiation
