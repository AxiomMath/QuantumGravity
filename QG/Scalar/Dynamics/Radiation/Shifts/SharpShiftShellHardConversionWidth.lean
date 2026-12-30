import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionEnergy

/-! The active-frequency ceiling and the spectral threshold are independent. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open QG.Canonical.BodyPlacement QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesConversion

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarConversion (spectatorFibres stageModeTransfer stageSpectatorTransfer stageSpectatorTransfer_read)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

open private ModeLp conversion_fibre_adjoint_read conversion_fock_column_cap conversionOutsideValue
  conversionOutsideValue_nonneg conversionModeCap_measurable conversion_fibre_cap_wave
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionEnergy
open private conversionLowModes conversionLowModes_measurable conversion_pair_active_cut
  conversion_scalar_active_cut from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionActive
open private conversion_transfer_add conversion_transfer_sum from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionTransfer

private theorem shell_hard_conversion_outside_low (c : Constants) {A T : ℝ} (hAT : A ≤ T) {n : ℕ}
    {p : Modes n} (hp : p ∈ conversionLowModes c A n) :
    conversionOutsideValue c T p.1 ≤ c.mass * (n*A) := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  change (∑ i : Fin n, if frequency c (p.1 i) ∈ Ioi T then 0 else frequency c (p.1 i)) ≤ _
  calc
    _ ≤ ∑ _ : Fin n, A := Finset.sum_le_sum fun i _ => by
      have h : frequency c (p.1 i) ∉ Ioi T := not_lt_of_ge ((hp i).trans hAT)
      rw [ite_eq_right h]
      exact hp i
    _ = _ := by simp

private theorem shell_hard_conversion_fibre_transfer {i o n : ℕ} (c : Constants) (A T b : ℝ)
    (hAT : A ≤ T) (hcost : c.mass * (o*A) ≤ b)
    (G : ModeLp i →L[ℂ] ModeLp o)
    (hG : ∀ u, hardModeCut (conversionLowModes_measurable c A o) (G u) = G u)
    (K : ModeLp (i+n) →L[ℂ] ModeLp (o+n))
    (hRead : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres o n (K u) x = G (spectatorFibres i n u x))
    (s : ℝ) (u : ModeLp (i+n))
    (hu : hardModeCut (conversionModeCap_measurable c T s (i+n)) u = u) :
    hardModeCut (conversionModeCap_measurable c T (s+b) (o+n)) (K u) = K u := by
  have hIn := conversion_fibre_cap_wave c T s u
  rw [hu] at hIn
  apply (spectatorFibres o n).injective
  apply Lp.ext
  filter_upwards [conversion_fibre_cap_wave c T (s+b) (K u), hIn, hRead u] with x hOut hInX hReadX
  apply Lp.ext
  by_cases hx : conversionOutsideValue c T x.1 ≤ s
  · have hLow := hardModeCut_ae (conversionLowModes_measurable c A o) (G (spectatorFibres i n u x))
    rw [hG] at hLow
    filter_upwards [hOut, hLow] with p hp hl
    rw [hp]
    by_cases hpCap : conversionOutsideValue c T p.1 + conversionOutsideValue c T x.1 ≤ s+b
    · rw [ite_eq_left hpCap]
    · rw [ite_eq_right hpCap, hReadX]
      have hpLow : p ∉ conversionLowModes c A o := fun h =>
        hpCap (by linarith only [shell_hard_conversion_outside_low c hAT h, hcost, hx])
      exact (hl.trans (indicator_of_notMem hpLow _)).symm
  · have hZ : spectatorFibres i n u x = 0 := by
      apply Lp.ext
      filter_upwards [hInX, Lp.coeFn_zero ℂ 2 (dm i)] with p hp hz
      rw [hp, hz, Pi.zero_apply]
      rw [ite_eq_right (by linarith only [lt_of_not_ge hx, conversionOutsideValue_nonneg c T p.1])]
    have hZout : spectatorFibres o n (K u) x = 0 := by rw [hReadX, hZ, map_zero]
    filter_upwards [hOut, Lp.coeFn_zero ℂ 2 (dm o)] with p hp hz
    rw [hp, hZout, hz, Pi.zero_apply]
    split_ifs <;> rfl

private theorem shell_hard_conversion_fock_transfer {i o n : ℕ} (c : Constants) (A T b : ℝ)
    (hAT : A ≤ T) (hcost : c.mass * (o*A) ≤ b)
    (G : ModeLp i →L[ℂ] ModeLp o)
    (hG : ∀ u, hardModeCut (conversionLowModes_measurable c A o) (G u) = G u)
    (K : ModeLp (i+n) →L[ℂ] ModeLp (o+n))
    (hRead : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres o n (K u) x = G (spectatorFibres i n u x)) :
    SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) b
      (hardFockCollision (completedSectors.fock c.hbar) K) := by
  let X := impulseHardOutsideEnergy completedSectors c T
  let C := hardFockColumn (completedSectors.fock c.hbar)
  intro s v hv
  let M := hardModeCut (conversionModeCap_measurable c T (s+b) (o+n))
  let P := X.P (Iic (s+b))
  have hc := conversion_fock_column_cap c T s (i+n)
  have hcap : hardModeCut (conversionModeCap_measurable c T s (i+n)) (C (i+n) v) = C (i+n) v :=
    (DFunLike.congr_fun hc.symm v).trans (congrArg (C (i+n)) hv)
  have hm : M (K (C (i+n) v)) = K (C (i+n) v) := shell_hard_conversion_fibre_transfer c A T b hAT hcost G hG K hRead s _ hcap
  have hp : (C (o+n)).comp P = M.comp (C (o+n)) := conversion_fock_column_cap c T (s+b) (o+n)
  have hAdj : P.comp (C (o+n)).adjoint = (C (o+n)).adjoint.comp M := by
    have hP : P.adjoint = P := (X.symm _ measurableSet_Iic).adjoint_eq
    have hM : M.adjoint = M :=
      (hardModeCut_selfAdjoint (conversionModeCap_measurable c T (s+b) (o+n))).adjoint_eq
    have h := congrArg ContinuousLinearMap.adjoint hp
    simpa only [ContinuousLinearMap.adjoint_comp, hM, hP] using h
  change (P.comp (C (o+n)).adjoint) (K (C (i+n) v)) = (C (o+n)).adjoint (K (C (i+n) v))
  rw [hAdj, ContinuousLinearMap.comp_apply, hm]

private theorem shell_hard_conversion_cut_adjoint {i o : ℕ} (c : Constants) (T : ℝ)
    (G : ModeLp i →L[ℂ] ModeLp o)
    (hG : ∀ u, G (hardModeCut (conversionLowModes_measurable c T i) u) = G u) :
    ∀ u, hardModeCut (conversionLowModes_measurable c T i) (G.adjoint u) = G.adjoint u := by
  let P := hardModeCut (conversionLowModes_measurable c T i)
  have h : G.comp P = G := ContinuousLinearMap.ext hG
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, (hardModeCut_selfAdjoint (conversionLowModes_measurable c T i)).adjoint_eq] at h'
  exact DFunLike.congr_fun h'

/-- The installed active generator transfers at most three active-leg
energies. No smallness or energy covariance of the supplied pair dyad
is needed for this uniform transfer width. -/
theorem shell_hard_conversion_stage_transfer (D : ℕ → ModeLp 1 →L[ℂ] ModeLp 2)
    {c : Constants} {a A T : ℝ} (ha : 0 < a) (hA : c.length*(6*a) ≤ A) (hAT : A ≤ T) (B : ℝ) :
    SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) (c.mass*(3*A))
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B) := by
  let X := impulseHardOutsideEnergy completedSectors c T
  let b := c.mass*(3*A)
  let F := completedSectors.fock c.hbar
  have hA₀ : 0 ≤ A := (show 0 ≤ c.length * (6*a) from by positivity [show 0 ≤ c.length from Real.sqrt_nonneg _]).trans hA
  have hCost {n : ℕ} (hn : n ≤ 3) : c.mass * (n*A) ≤ b :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hA₀) (Real.sqrt_nonneg _)
  obtain ⟨hPI,hPO⟩ := conversion_pair_active_cut D ha hA B
  obtain ⟨hSI,hSO⟩ := conversion_scalar_active_cut ha hA B
  let P := stagePairTransfer D c a B
  let S := stageModeTransfer c ha B
  have hPair (n : ℕ) : SharpConversionTransfer X b (pairFockRow D c F a B n) :=
    (shell_hard_conversion_fock_transfer c A T b hAT (hCost (by decide : 2 ≤ 3)) P hPO _
      (pairSpectatorTransfer_read D c a B n)).smul (pairBoseCoefficient n : ℂ)
  have hPair' (n : ℕ) : SharpConversionTransfer X b (pairFockRow D c F a B n).adjoint := by
    rw [pairFockRow_adjoint]
    exact (shell_hard_conversion_fock_transfer c A T b hAT (hCost (by decide : 1 ≤ 3)) P.adjoint
      (shell_hard_conversion_cut_adjoint c A P hPI) _
      (conversion_fibre_adjoint_read P _ (pairSpectatorTransfer_read D c a B n))).smul (pairBoseCoefficient n : ℂ)
  have hScalar (n : ℕ) : SharpConversionTransfer X b (ScalarConversion.stageFockRow c F ha B n) :=
    (shell_hard_conversion_fock_transfer c A T b hAT (hCost (by decide : 3 ≤ 3)) S hSO _
      (stageSpectatorTransfer_read c ha B n)).smul (ScalarConversion.boseCoefficient n : ℂ)
  have hScalar' (n : ℕ) : SharpConversionTransfer X b (ScalarConversion.stageFockRow c F ha B n).adjoint := by
    rw [ScalarConversion.stageFockRow_adjoint]
    exact (shell_hard_conversion_fock_transfer c A T b hAT (hCost (by decide : 1 ≤ 3)) S.adjoint
      (shell_hard_conversion_cut_adjoint c A S hSI) _
      (conversion_fibre_adjoint_read S _ (stageSpectatorTransfer_read c ha B n))).smul
        (ScalarConversion.boseCoefficient n : ℂ)
  have hSum : SharpConversionTransfer X b (stageFockTransfer D c F ha B) :=
    conversion_transfer_add (conversion_transfer_sum _ _ fun j _ => hPair j)
      (conversion_transfer_sum _ _ fun j _ => hScalar j)
  have hAdj : SharpConversionTransfer X b (stageFockTransfer D c F ha B).adjoint := by
    rw [stageFockTransfer_adjoint, pairFockTransfer, ScalarConversion.stageFockTransfer, _root_.map_sum, _root_.map_sum]
    exact conversion_transfer_add (conversion_transfer_sum _ _ fun j _ => hPair' j)
      (conversion_transfer_sum _ _ fun j _ => hScalar' j)
  have hNeg := hAdj.smul (-1)
  rw [neg_one_smul] at hNeg
  rw [stageFockHamiltonian, sub_eq_add_neg]
  exact (((conversion_transfer_add hSum hNeg).smul Complex.I).smul _)

end QG.Scalar.Dynamics.Radiation
