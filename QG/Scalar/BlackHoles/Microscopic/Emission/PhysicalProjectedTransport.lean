import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalContactDrift
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalReferenceTransport
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalTransportPaths

/-! Fitted transport for the original projected score and its terminal capacity. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalProjectedTransport

open QG.Scalar.Evaporation AutonomousScoreLimit AutonomousScoreTransport AutonomousMomentTransport TerminalWalkScore
open MainMassReference MainMassFlight PhysicalThird PhysicalVarianceQuadrature MainPrefix
open private flight_reference_mem from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
open private logarithmic_power_div_tendsto from QG.Scalar.BlackHoles.Microscopic.Emission.MainTerminalCapacityRemainder

variable {F : Barrier}

/-- The selected rows are the finite-design derivatives at each original
mass reference, in the normalized mass and entropy coordinates. -/
def InstalledDerivative (W : Cut F) : Prop :=
  ∀ j < W.steps, ∀ i, W.derivative j i = physicalDriftDerivative W.mesh F (W.reference j 0) i

/-- Uniform (L^1) error for the actual projected score before the
terminal capacity expansion. The probability is the original walk law,
including the exceptional mass and off-main sources. -/
theorem projectedError_flight_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2)
    (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) :
    ∃ Mmin C : ℝ, 0 ≤ C ∧ ∀ W : Cut F, Mmin ≤ W.setting.2.1 →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      InstalledEntropyReference W → InstalledDerivative W →
      W.projectedError ≤ C * (length₂ W.setting ^ 4 / W.setting.2.1) := by
  obtain ⟨Mcontact, A, hA, hcontact⟩ :=
    eventually_mainContactDrift_le F modes ρ rmax a H x K hρ hr ha haH hx hx2 hK
  obtain ⟨G, hG, hdrift⟩ := physicalDrift_uniform F modes ρ rmax a H x K hρ ha hx (ha.le.trans haH) hK
  obtain ⟨Mdev, B, hB, hdev⟩ := eventually_fineDeviationMass_le_rpow F modes ρ a x H K Y E margin 12
    hρ ha hx (ha.le.trans haH) hK hY hE hmargin
  have hsmall := MainMassAsymptotic.noise_tendsto_zero.const_mul B
  rw [mul_zero] at hsmall
  obtain ⟨Msmall, hsmall'⟩ := eventually_atTop.mp (hsmall.eventually_le_const hmargin)
  let Cₒ := 4 * (K + 1) + G + 4 * Dcap
  let Cₑ := E + G ^ 2
  let T := Real.exp (Y * Dcap) * (4 * rmax + 1)
  have hrmax := hρ.le.trans hr
  have hCₒ : 0 ≤ Cₒ := by unfold Cₒ; positivity
  have hCₑ : 0 ≤ Cₑ := by unfold Cₑ; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨max Mcontact (max Mdev Msmall), T * Y * (A + Cₑ + G * (B ^ 2 + 4) + Cₒ), by positivity, ?_⟩
  intro W hW fit hentropy hDmatch
  let M := W.setting.2.1
  let L := length₂ W.setting
  let dt := physicalStep W.setting
  let J := Icc W.mesh.x₀ 2
  let f := physicalDrift W.mesh F
  let δ := B * MainMassAsymptotic.noise M
  let ε := (M ^ (12 : ℕ))⁻¹
  have hM : 0 < M := by simpa only [M, fit.radius_eq] using W.radius_pos
  have hδ : 0 ≤ δ := by unfold δ MainMassAsymptotic.noise; positivity
  have hδsmall : δ ≤ margin := hsmall' M ((le_max_right _ _).trans ((le_max_right _ _).trans hW))
  have hn := fit.horizon
  obtain ⟨lo, flight, he, hlo, htime, hmass⟩ := fit.fitted
  have hmain : main W.mesh W.initial :=
    ⟨(le_div_iff₀ hM).mp ((le_add_of_nonneg_right hmargin.le).trans (hlo.trans flight.ordered)), fit.entry_upper⟩
  have hlocal {l : ℕ} (hl : main W.mesh l) := hcontact ((le_max_left _ _).trans hW)
    W.mesh fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper fit.main_lower fit.modes_subset fit.mode_count W.gates hl
  obtain ⟨hM₁, hL₁, hLM, _⟩ := hlocal hmain
  have hL := zero_lt_one.trans_le hL₁
  have hdt := physicalStep_pos hM hL
  have hlo' : 0 < lo := (hx.trans_le fit.main_lower).trans_le ((le_add_of_nonneg_right hmargin.le).trans hlo)
  have hrange (t : ℝ) : flight.position t ∈ Icc x 2 := by
    have hp := flight.position_mem t
    refine ⟨fit.main_lower.trans ((le_add_of_nonneg_right hmargin.le).trans (hlo.trans hp.1)), ?_⟩
    exact hp.2.trans ((div_le_iff₀ hM).mpr fit.entry_upper)
  have href (j : ℕ) (hj : j ≤ W.steps) : W.reference j 0 = physicalSample flight j :=
    sampledMass_eq W flight fit.radius_eq (hmass j hj)
  have hAref (j : ℕ) (hj : j ≤ W.steps) : W.reference j 1 = flightEntropy flight ((j : ℝ) * dt) :=
    installedEntropy_eq W hentropy flight hdt.le htime hj
  have hzeroX : W.reference 0 0 = scaledLevel W.setting W.radius W.initial := by
    rw [href 0 (Nat.zero_le _), fit.radius_eq]
    change flight.position ((0 : ℕ) * dt) = IdleLaw.mass W.setting W.initial / M
    simp only [Nat.cast_zero, zero_mul, flight.position_zero, M]
  have hzeroA : W.reference 0 1 = 0 := by
    rw [hAref 0 (Nat.zero_le _), Nat.cast_zero, zero_mul, flightEntropy_zero]
  have hrefJ (j : ℕ) (hj : j ≤ W.steps) : W.reference j 0 ∈ J := by
    have hb := flight_reference_mem W fit j hj
    exact ⟨(le_add_of_nonneg_right hmargin.le).trans hb.1, hb.2⟩
  have hsub : J ⊆ Icc x 2 := Icc_subset_Icc fit.main_lower le_rfl
  obtain ⟨hD, hDlip⟩ := hdrift W.mesh hM hL₁ fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper
    fit.mode_count fit.modes_subset
  have hTaylor (j : ℕ) (hj : j < W.steps) (y : ℝ) (hy : y ∈ J) (i : Fin 2) :
      |f y i - f (W.reference j 0) i - W.derivative j i * (y - W.reference j 0)| ≤
        G * (y - W.reference j 0) ^ 2 := by
    rw [hDmatch j hj i]
    exact drift_taylor_of_lipschitz_derivative (convex_Icc x 2) hG (hsub (hrefJ j hj.le))
      (hsub hy) (fun z hz => (hD z hz i).2.2) (fun z hz => hDlip z hz _ (hsub (hrefJ j hj.le)) i)
  have hc (j : ℕ) (_ : j < W.steps) (l : ℕ) (_ : l ≤ W.initial)
      (_ : l ∈ stationaryUsed W.mesh) (hl : scaledLevel W.setting W.radius l ∈ J) (i : Fin 2) :
      |fluctuationDrift W.gates W.radius l i -
        (W.contactLength / W.radius) * f (scaledLevel W.setting W.radius l) i| ≤
        A * (L ^ 3 / M ^ 3) := by
    have h' : IdleLaw.mass W.setting l / M ∈ Icc W.mesh.x₀ 2 := by
      simpa only [fit.radius_eq, scaledLevel, IdleLaw.mass] using hl
    have hl' : main W.mesh l := ⟨(le_div_iff₀ hM).mp h'.1, (div_le_iff₀ hM).mp h'.2⟩
    simpa only [fit.radius_eq, fit.length_eq, scaledLevel, IdleLaw.mass] using (hlocal hl').2.2.2 i
  have heuler (j : ℕ) (hj : j < W.steps) (i : Fin 2) :
      |(W.contactLength / W.radius) * f (W.reference j 0) i -
        W.radius * (W.reference (j + 1) i - W.reference j i)| ≤ Cₑ * (L ^ 2 / M ^ 3) := by
    have hj' : j + 1 ≤ W.steps := Nat.succ_le_of_lt hj
    have ht : ((j + 1 : ℕ) : ℝ) * dt ≤ flight.duration :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hdt.le).trans htime
    have hnormalized : |W.reference (j + 1) i - W.reference j i - dt * f (W.reference j 0) i| ≤ Cₑ * dt ^ 2 := by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
      · rw [href _ hj', href _ hj.le]
        change |physicalSample flight (j + 1) - physicalSample flight j -
          dt * -mainMassRate W.mesh F (physicalSample flight j)| ≤ _
        rw [mul_neg, sub_neg_eq_add]
        exact (physical_euler_defect flight hM hL j ht).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg G) |>.trans' he) (sq_nonneg dt))
      · rw [hAref _ hj', hAref _ hj.le, href _ hj.le]
        exact (flightEntropy_euler_defect W flight hM hL hlo' hG hrange hD j ht).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (sq_nonneg dt))
    have hmul : W.contactLength / W.radius = M * dt := by
      rw [fit.radius_eq, fit.length_eq]
      change L / M = M * (L / M ^ 2)
      field_simp [hM.ne']
    rw [hmul, fit.radius_eq, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hM, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hnormalized hM.le).trans_eq (by
      change M * (Cₑ * (L / M ^ 2) ^ 2) = _
      field_simp [hM.ne'])
  have houtside (j : ℕ) (hj : j < W.steps) (l : ℕ) (hlm : l ≤ W.initial)
      (hl : l ∈ stationaryUsed W.mesh) (_ : scaledLevel W.setting W.radius l ∉ J) (i : Fin 2) :
      |fluctuationDrift W.gates W.radius l i - (W.contactLength / W.radius) *
        (f (W.reference j 0) i + W.derivative j i * (scaledLevel W.setting W.radius l - W.reference j 0))|
        ≤ Cₒ * M ^ 6 := by
    have hm := (mass_mono W.domain.spacing_pos.le hlm).trans fit.entry_upper
    have hactual := fluctuationDrift_le_massPower W.gates hl hK fit.mode_count hM₁ hL₁ hLM hm i
    have hf := (hD _ (hsub (hrefJ j hj.le)) i).1
    have h := exitDriftDefect_le W.gates W.radius_pos W.contactLength_nonneg W.domain.spacing_pos.le hlm i (x := W.reference j 0)
      (fit.derivative_bound j hj i) (by simpa only [fit.radius_eq] using hactual) hf
    have hmass' : scaledLevel W.setting W.radius W.initial ≤ 2 := by
      simpa only [scaledLevel, fit.radius_eq, IdleLaw.mass] using (div_le_iff₀ hM).mpr fit.entry_upper
    have hx' : |W.reference j 0| ≤ 2 := by
      rw [abs_of_nonneg ((hx.trans_le fit.main_lower).le.trans (hrefJ j hj.le).1)]
      exact (hrefJ j hj.le).2
    have hlevel₀ : 0 ≤ scaledLevel W.setting W.radius W.initial :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) W.domain.spacing_pos.le) W.radius_pos.le
    have hnonneg : 0 ≤ G + Dcap * (scaledLevel W.setting W.radius W.initial + |W.reference j 0|) :=
      add_nonneg hG (mul_nonneg hDcap (add_nonneg hlevel₀ (abs_nonneg _)))
    have hratio : W.contactLength / W.radius ≤ 1 := by
      rw [fit.radius_eq, fit.length_eq]
      exact (div_le_one hM).mpr hLM
    have hcap : G + Dcap * (scaledLevel W.setting W.radius W.initial + |W.reference j 0|) ≤ G + 4 * Dcap := by
      have hb := mul_le_mul_of_nonneg_left (add_le_add hmass' hx') hDcap
      linarith only [hb]
    have htail := (mul_le_mul hratio hcap hnonneg zero_le_one).trans_eq (one_mul _)
    refine h.trans (add_le_add le_rfl htail |>.trans ?_)
    have hpow : 1 ≤ M ^ 6 := one_le_pow₀ hM₁
    calc
      _ ≤ 4 * (K + 1) * M ^ 6 + (G + 4 * Dcap) * M ^ 6 :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hpow)
      _ = Cₒ * M ^ 6 := by unfold Cₒ; ring
  have hdev' := hdev ((le_max_left _ _).trans ((le_max_right _ _).trans hW)) W.mesh fit.rate_lower
    fit.low_lower fit.main_lower fit.high_upper fit.mode_count fit.modes_subset W.gates W.steps W.initial
    fit.entry_upper flight he hlo hn htime
  have hεeq : M ^ (-12 : ℝ) = ε := by
    rw [show (-12 : ℝ) = -(12 : ℝ) by rfl, Real.rpow_neg hM.le]
    norm_num [ε]
  have hdev'' : eventMass W.gates W.steps W.initial
      (deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ) ≤ ENNReal.ofReal ε := by
    refine (eventMass_le _ _ _ (fun w _ hw => ?_)).trans
      (hdev'.trans_eq (congrArg ENNReal.ofReal hεeq))
    obtain ⟨j, hj, h⟩ := hw
    exact ⟨j, hj, by simpa only [href j hj] using h⟩
  obtain ⟨hSq, hExit⟩ := flight_massSquareSum_and_exit_le W hx hδ hδsmall (by unfold ε; positivity) fit hdev''
  have htrans := projectedScore_transport_l1 W.domain W.gates W.steps W.initial W.initial_mem
    W.radius_pos W.contactLength_nonneg hDcap hG W.reference W.derivative f J hzeroX hzeroA
    (fun _ => A * (L ^ 3 / M ^ 3)) (fun _ => Cₑ * (L ^ 2 / M ^ 3)) (fun _ => Cₒ * M ^ 6)
    (fun _ _ => by positivity) (fun _ _ => by positivity) fit.derivative_bound hTaylor hc heuler houtside
  let U := (W.steps : ℝ) * (A * (L ^ 3 / M ^ 3) + Cₑ * (L ^ 2 / M ^ 3) +
    (L / M * G) * (δ ^ 2 + 4 * ε) + (Cₒ * M ^ 6) * ε)
  have hterm : rowNorm (terminalScoreRow W.mesh (W.reference W.steps 0)) ≤ 4 * rmax + 1 := by
    have hmem := hsub (hrefJ _ le_rfl)
    have hrate : 0 ≤ W.mesh.rate := hρ.le.trans fit.rate_lower
    change |-2 * W.mesh.rate * W.reference W.steps 0| + |(1 : ℝ)| ≤ _
    rw [show -2 * W.mesh.rate * W.reference W.steps 0 =
      -(2 * (W.mesh.rate * W.reference W.steps 0)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hrate (hx.le.trans hmem.1))), abs_one]
    have h := mul_le_mul fit.rate_upper hmem.2 (hx.le.trans hmem.1) hrmax
    linarith only [h]
  have htime' : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2 * Dcap) ≤ Y * Dcap := by
    rw [fit.radius_eq, fit.length_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn hDcap
  have hfactor := mul_le_mul (Real.exp_le_exp.mpr htime') hterm (by unfold rowNorm; positivity) (by positivity)
  have hsumBound : W.projectedError ≤ T * U := by
    change W.projectedError ≤ _ at htrans
    refine htrans.trans (mul_le_mul hfactor ?_ ?_ hT)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, fit.radius_eq, fit.length_eq]
      change (W.steps : ℝ) * (A * (L ^ 3 / M ^ 3) + Cₑ * (L ^ 2 / M ^ 3)) +
        (L / M * G) * massSquareSum W.domain W.gates M W.reference W.steps W.initial +
        ((W.steps : ℝ) * (Cₒ * M ^ 6)) * compactExitMass W.domain W.gates M J W.steps W.initial ≤ U
      have hsq' := mul_le_mul_of_nonneg_left hSq (show 0 ≤ L / M * G by positivity)
      rw [fit.radius_eq] at hsq'
      have hExit' := mul_le_mul_of_nonneg_left hExit (show 0 ≤ (W.steps : ℝ) * (Cₒ * M ^ 6) by positivity)
      rw [fit.radius_eq] at hExit'
      refine (add_le_add (add_le_add le_rfl hsq') hExit').trans_eq ?_
      unfold U
      ring
    · have hsq₀ : 0 ≤ massSquareSum W.domain W.gates W.radius W.reference W.steps W.initial :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          smul_nonneg (pathWeight_nonneg _ _ _ _) (sq_nonneg _)
      have he₀ : 0 ≤ compactExitMass W.domain W.gates W.radius J W.steps W.initial := by
        unfold compactExitMass expectation
        refine Finset.sum_nonneg fun w _ => smul_nonneg (pathWeight_nonneg _ _ _ _) ?_
        change 0 ≤ (if compactExit W.setting W.radius J W.steps W.initial w then (1 : ℝ) else 0)
        split_ifs <;> norm_num
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => by positivity)
        (mul_nonneg (mul_nonneg (div_nonneg W.contactLength_nonneg W.radius_pos.le) hG) hsq₀))
        (mul_nonneg (Finset.sum_nonneg fun j _ => by positivity) he₀)
  have hnML : (W.steps : ℝ) * L ≤ Y * M ^ 2 := by
    have hh := hn
    change (W.steps : ℝ) * (L / M ^ 2) ≤ Y at hh
    rw [← mul_div_assoc] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mp hh
  have hnM : (W.steps : ℝ) ≤ Y * M ^ 2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hL₁).trans hnML
  have hδeq : δ = B * (L ^ 2 / M) := rfl
  have hL₂₄ : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL₁ (by decide)
  have hLn : 1 ≤ L ^ 4 := one_le_pow₀ hL₁
  have hLt : L ≤ L ^ 4 := le_self_pow₀ hL₁ (by decide)
  have hbulk : (W.steps : ℝ) * (A * (L ^ 3 / M ^ 3) + Cₑ * (L ^ 2 / M ^ 3)) ≤
      Y * ((A + Cₑ) * (L ^ 4 / M)) := calc
    _ = ((W.steps : ℝ) * L) * ((A * L ^ 2 + Cₑ * L) / M ^ 3) := by field_simp [hM.ne']
    _ ≤ (Y * M ^ 2) * ((A * L ^ 2 + Cₑ * L) / M ^ 3) :=
      mul_le_mul_of_nonneg_right hnML (by positivity)
    _ = Y * ((A * L ^ 2 + Cₑ * L) / M) := by field_simp [hM.ne']
    _ ≤ Y * (((A + Cₑ) * L ^ 4) / M) := by
      have hnum := add_le_add (mul_le_mul_of_nonneg_left hL₂₄ hA)
        (mul_le_mul_of_nonneg_left hLt hCₑ)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (hnum.trans_eq (by ring)) hM.le) hY.le
    _ = _ := by ring
  have hinv (q : ℕ) (hq : q + 1 ≤ 12) : M ^ q * ε ≤ L ^ 4 / M := by
    change M ^ q * (M ^ (12 : ℕ))⁻¹ ≤ L ^ 4 / M
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hM _) hM, ← pow_succ]
    exact (pow_le_pow_right₀ hM₁ hq).trans (le_mul_of_one_le_left (pow_nonneg hM.le _) hLn)
  have hε₁ : M * ε ≤ L ^ 4 / M := by simpa only [pow_one] using hinv 1 (by decide)
  have hstate : (W.steps : ℝ) * ((L / M * G) * (δ ^ 2 + 4 * ε)) ≤
      Y * (G * (B ^ 2 + 4) * (L ^ 4 / M)) := calc
    _ = ((W.steps : ℝ) * L) * (G * (δ ^ 2 + 4 * ε) / M) := by ring
    _ ≤ (Y * M ^ 2) * (G * (δ ^ 2 + 4 * ε) / M) :=
      mul_le_mul_of_nonneg_right hnML (by unfold ε; positivity)
    _ = Y * (G * (B ^ 2 * (L ^ 4 / M) + 4 * (M * ε))) := by
      rw [hδeq]
      field_simp [hM.ne']
    _ ≤ _ := by
      rw [mul_assoc G, add_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hε₁ (by norm_num))) hG) hY.le
  have hε₂ := hinv 8 (by decide)
  have hexception : (W.steps : ℝ) * ((Cₒ * M ^ 6) * ε) ≤ Y * (Cₒ * (L ^ 4 / M)) := calc
    _ ≤ (Y * M ^ 2) * ((Cₒ * M ^ 6) * ε) := mul_le_mul_of_nonneg_right hnM (by unfold ε; positivity)
    _ = Y * (Cₒ * (M ^ 8 * ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε₂ hCₒ) hY.le
  have hU : U ≤ Y * (A + Cₑ + G * (B ^ 2 + 4) + Cₒ) * (L ^ 4 / M) := by
    unfold U
    linarith only [hbulk, hstate, hexception]
  exact hsumBound.trans ((mul_le_mul_of_nonneg_left hU hT).trans_eq (by ring))

end QG.Scalar.Microscopic.PhysicalProjectedTransport
