import QG.Scalar.Fields.Newton.Profiles.NewtonProfileCount
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! The joint graph of a Newton profile column on the incident band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Hilbert}

private theorem number_cut_of_joint_cut (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    {a : ℝ} {v : H.E} (hv : (S.jointEnergy h 1).P (Iic a) v = v) :
    (S.fock h).number.P (Iic a) v = v := by
  apply S.ext
  intro n
  have hJoint := (shellEnergy h 1).spectral_event S (Iic a) measurableSet_Iic n v
  change (∀ᵐ k ∂volume, S.wave n ((S.jointEnergy h 1).P (Iic a) v) k = _) at hJoint
  rw [hv] at hJoint
  filter_upwards [(S.fock h).count (Iic a) measurableSet_Iic n v, hJoint] with k hNumber hJoint
  change S.wave n ((S.fock h).number.P (Iic a) v) k =
    (if (n : ℝ) ∈ Iic a then S.wave n v k else 0) at hNumber
  rw [hNumber]
  by_cases hn : (n : ℝ) ∈ Iic a
  · rw [ite_eq_left hn]
  · have hEnergy : 0 ≤ (freeTotal h k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun i _ => mul_nonneg hh (norm_nonneg (k i))
    have hOutside : (shellEnergy h 1).value n k ∉ Iic a := by
      rw [shellEnergy_value, mul_one]
      exact fun hj => hn ((le_add_of_nonneg_left hEnergy).trans hj)
    rw [ite_eq_right hn]
    exact (hJoint.trans (ite_eq_right hOutside)).symm

private theorem joint_graph_of_number_cut (S : Sectors H) (c : Constants)
    {a : ℝ} (ha : 0 ≤ a) {v z : H.E}
    (hv : (S.fock c.hbar).number.P (Iic a) v = v)
    (hz : Graph ((S.fock c.hbar).energy.power 16) v z) :
    (S.jointEnergy c.hbar 1).graphBound 16 v ((1+a)^16 * ‖z‖) := by
  let A := registrationShell c.hbar c.quantum.le
  let R := A.spectral S
  let band : Set RegistrationShell := (fun p => p.1.2) ⁻¹' Iic a
  let e (p : RegistrationShell) := powerSymbol 16 p.1.1
  let j (p : RegistrationShell) := powerSymbol 16 (p.1.1 + p.1.2)
  have hBand : MeasurableSet band := (measurable_snd.comp measurable_subtype_coe) measurableSet_Iic
  have he : Measurable e := (powerMeas 16).comp (by fun_prop)
  have hj : Measurable j := (powerMeas 16).comp (by fun_prop)
  have hProj : R.P band v = v := by
    refine Eq.trans ?_ hv
    apply S.ext
    intro n
    filter_upwards [A.spectral_event S band hBand n v, (S.fock c.hbar).count (Iic a)
      measurableSet_Iic n v] with k hA hN
    have hEq : A.value n k ∈ band ↔ (n : ℝ) ∈ Iic a := Iff.rfl
    rw [hA, hEq]
    exact hN.symm
  have hSupport : ∀ᵐ p ∂(R.law v), p ∈ band := by
    rw [ae_iff]
    apply (lawZero R hBand.compl v).mpr
    have h := DFunLike.congr_fun (R.inter bandᶜ band hBand.compl hBand) v
    rw [compl_inter_self, (lawZero R MeasurableSet.empty v).mp measure_empty,
      mul_apply_eq_comp, hProj] at h
    exact h.symm
  have hE : Graph (R.mult e) v z :=
    (A.spectral_graph S he v z).mpr ((S.energy_graph (powerMeas 16) v z).mp hz)
  have hDom : ∀ᵐ p ∂(R.law v), ‖j p‖ ≤ (1+a)^16 * ‖e p‖ := by
    filter_upwards [hSupport] with p hp
    have hp' : p.1.2 ≤ a := hp
    have he₀ : 0 ≤ p.1.1 := p.2.1
    have hj₀ : 0 ≤ p.1.1 + p.1.2 := add_nonneg p.2.1 p.2.2
    have hProduct : 1 + (p.1.1+p.1.2) ≤ (1+a)*(1+p.1.1) := by
      nlinarith only [hp', mul_nonneg ha he₀]
    simp only [e, j, powerSymbol, Real.rpow_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1+p.1.1) _),
      Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1+(p.1.1+p.1.2)) _)]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hProduct 16
  obtain ⟨y, hy, hyN⟩ := graphOfDomination hj he hE (by positivity) hDom
  refine ⟨y, ((shellEnergy c.hbar 1).spectral_graph S (powerMeas 16) v y).mpr ?_, hyN⟩
  intro n
  simpa only [A, j, registrationShell, shellEnergy_value, mul_one] using
    (A.spectral_graph S hj v y).mp hy n

/-- On the incoming joint band, the actual ordered profile pair has
joint order-16 graph norm at most `L^3`, uniformly in its insertions
and in the incident vector satisfying the stated free graph bounds. -/
theorem newton_profile_pair_joint (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ (B t u : ℝ) {f : Amp},
      Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      ∀ (T : NewtonProfileInsertion completedSectors c L B t f)
        (V : NewtonProfileInsertion completedSectors c L B u f)
        (χ ψ : ℝ → ℝ) (x y ε : ℝ),
      let E := (completedSectors.fock c.hbar).energy
      let J := completedSectors.jointEnergy c.hbar 1
      let P := newtonProfilePair χ ψ x y ε T.additive T.linear V.additive V.linear
      movingCoreBound P 16 (16+44) (L^(1/4:ℝ)) →
      ∀ v : movingEnergyCore E, J.P (Iic (L^(1/8:ℝ))) v.1 = v.1 →
        ‖movingCorePower E 60 v‖ ≤ L^(1/4:ℝ) →
        J.graphBound 16 (P v).1 (L^3) := by
  have hEdge : ∀ᶠ L : ℝ in atTop, 23 ≤ L^(1/8:ℝ) :=
    tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)) _
  have hFactor : ∀ᶠ L : ℝ in atTop, (2:ℝ)^16 ≤ L^(1/2:ℝ) :=
    tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)) _
  filter_upwards [eventually_gt_atTop (0:ℝ), hEdge, hFactor] with L hL hEdgeL hFactorL
  intro B t u f hf hfW T V χ ψ x y ε E J P hP v hv hV
  let a := L^(1/8:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hL.le _
  have hCount := number_cut_of_joint_cut completedSectors c.quantum.le hv
  have hOut := newton_profile_pair_count T V hf hfW χ ψ x y ε a v hCount
  let z := movingCorePower E 16 (P v)
  have hz : Graph (E.power 16) (P v).1 z := by
    simpa only [z, Nat.cast_ofNat] using movingCorePower_graph E 16 (P v)
  obtain ⟨b, hb, hbN⟩ := joint_graph_of_number_cut completedSectors c
    (a := a+22) (by positivity) hOut hz
  have hzN : ‖z‖ ≤ L^(1/2:ℝ) := calc
    _ ≤ L^(1/4:ℝ) * L^(1/4:ℝ) :=
      (hP v).trans (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg hL.le _))
    _ = _ := by rw [← Real.rpow_add hL]; norm_num
  have haPow : a^16 = L^2 := by
    rw [show a = L^(1/8:ℝ) from rfl, ← Real.rpow_mul_natCast hL.le]
    norm_num
  have hEdgeLe : 1 + (a+22) ≤ 2*a := by
    change 23 ≤ a at hEdgeL
    linarith only [hEdgeL]
  refine ⟨b, hb, hbN.trans ?_⟩
  calc
    _ ≤ (2*a)^16 * L^(1/2:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hEdgeLe 16) hzN (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^16 * L^2 * L^(1/2:ℝ) := by rw [mul_pow, haPow]
    _ ≤ L^(1/2:ℝ) * L^2 * L^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactorL (sq_nonneg _))
        (Real.rpow_nonneg hL.le _)
    _ = L^2 * (L^(1/2:ℝ) * L^(1/2:ℝ)) := by ring
    _ = L^3 := by rw [← Real.rpow_add hL]; norm_num [pow_succ]

end QG.Scalar.Fields
