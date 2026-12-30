import QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Witness.Elementary

/-! The clipped moment on both depth-zero source heads of the marked opening. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BindingRanges (emissionPrice)
open QG.Canonical.BodyPlacement (bandLegs markerBand nearestScale partnerBand)

namespace QG.Scalar.Fields

open QG.Boson QG.Witness QG.Recognition QG.Spectral
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevel_energy physicalLevels)
open QG.Scalar.Binding.HardLarge (frequency_nonneg nearestScale_one_le placed_wave_support)
open private sum_union_le from QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell
open private nearest_ratio_le high_energy_le_power from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyUpper
open private energy_wave kineticBand from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyProjection
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private response_clipped_leg_cap response_moment_on_indices response_moment_on_finite_count
  response_clipped_cut_wave response_clipped_cut_fixes_inserted
  from QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment

set_option autoImplicit false
set_option maxHeartbeats 1500000

private def markedPolygonMomentCoefficient (c : Constants) {b : Radius} (p : Body.Calibration b) : ℝ :=
  6 * ((2 : ℝ) ^ (8/15 : ℝ) / c.length) + 38 * (2 : ℝ) ^ (23/15 : ℝ) +
    (((16 : ℝ) ^ (1/4 : ℝ) / c.length) ^ (8/15 : ℝ) / c.length *
      (16 * (Body.kappa p true) ^ (-8/3 : ℝ) + 28)) * (4.2 : ℝ) ^ (23/15 : ℝ)

/-- The selected residual tests and the actual inserted carrier give an
order-23/15 clipped sum on the original tuple. The high-branch filling
uses its mass-specific energy cap together with the small individual legs. -/
private theorem marked_emission_inserted_clipped_moment
    {c : Constants} {b : Radius} (p : Body.Calibration b) {s : IdleLaw.Setting}
    {τ C e : ℝ} {initial n : ℕ} {k : Shell n} {σ : Spins n}
    (hC : C ≤ r s.1 ^ (1/10 : ℝ)) (hτ : τ ≤ 1/2048)
    (hMass : ∀ j ≤ initial, mass s j ≤ 4.2 * r s.1)
    (hAllowed : EmissionRest.Allowed c p s initial e τ C k σ)
    (odd : Bool) (q : CarrierMomenta) :
    responseMomentObservable.value (16 + scalarCount odd + n) (insertMomenta c odd q k) ≤
      markedPolygonMomentCoefficient c p * r s.1 ^ (23/15 : ℝ) := by
  classical
  let R := r s.1
  let α : ℝ := 23/15
  let β : ℝ := 8/15
  let edge := (2 : ℝ)^α
  let U := (2 : ℝ)^β / c.length
  let V := (16 : ℝ) ^ (1/4 : ℝ) / c.length
  let K := 16 * (Body.kappa p true) ^ (-8/3 : ℝ) + 28
  let A := V^β / c.length * K
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have hR₀ := zero_le_one.trans hR
  have hRα : R ≤ R ^ α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
      (show 1 ≤ α from by norm_num [α])
  have hOne : 1 ≤ R ^ α := hR.trans hRα
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hκ := QG.Scalar.Binding.PressureFillingPriceChart.price_kappa_pos p true
  have hA : 0 ≤ A := by dsimp [A, V, K]; positivity
  have hCarrier : (∑ i : Fin (16 + scalarCount odd),
      responseRemovalLeg (Fin.addCases (fun j : Fin 16 => c.length⁻¹ • q.1 j)
        (fun _ : Fin (scalarCount odd) => c.length⁻¹ • q.2) i)) ≤ 17 * edge := by
    calc
      _ ≤ ∑ _ : Fin (16 + scalarCount odd), edge :=
        Finset.sum_le_sum fun _ _ => response_clipped_leg_cap _
      _ = (16 + scalarCount odd : ℕ) * edge := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by cases odd <;> norm_num [scalarCount]) (by positivity)
  have hResidual : responseMomentObservable.value n k ≤
      (6 * U + 21 * edge + A * (4.2 : ℝ)^α) * R^α := by
    rcases hAllowed with hLow | ⟨m, hm, hThreshold, hHigh⟩
    · have hLowEnergy : (∑ i, frequency c (k i)) ≤ 6 * R := hLow.2.1.2
      have hTotal := response_moment_on_indices c k Finset.univ (show (0 : ℝ) ≤ 2 by norm_num)
        (fun j _ => min_le_left 2 ‖k j‖)
      change responseMomentObservable.value n k ≤ U * (∑ i, frequency c (k i)) at hTotal
      calc
        _ ≤ (6 * U) * R := by
          simpa only [mul_left_comm U 6, ← mul_assoc] using
            hTotal.trans (mul_le_mul_of_nonneg_left hLowEnergy hU)
        _ ≤ (6 * U) * R^α := mul_le_mul_of_nonneg_left hRα (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by have hEdge : 0 ≤ 21 * edge := by positivity
              have hExtra : 0 ≤ A * (4.2 : ℝ)^α := by positivity
              linarith only [hEdge, hExtra]) (by positivity)
    · let M := mass s m
      let filling := bandLegs c k (Body.filling (nearestScale M))
      let markers := bandLegs c k (markerBand (nearestScale M))
      let hard := bandLegs c k (Body.hardBand M)
      let partners := bandLegs c k (partnerBand s C)
      let rest := (filling ∪ markers ∪ hard ∪ partners)ᶜ
      let leg := fun i : Fin n => responseRemovalLeg (k i)
      have hNonnegative (i : Fin n) : 0 ≤ leg i := responseRemovalLeg_nonneg _
      have hM : 1 ≤ M := (Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 9/10)).trans hThreshold.le
      have hM₀ := zero_lt_one.trans_le hM
      have hNearest := nearestScale_one_le hM
      have hRatio := (div_le_iff₀ (zero_lt_one.trans_le hNearest)).mp (nearest_ratio_le hM)
      have hSize : M / 16 ≤ nearestScale M := by linarith
      have hFreq (i : Fin n) (hi : i ∈ filling) : min 2 ‖k i‖ ≤ V * M^(-1/4 : ℝ) := by
        have h : frequency c (k i) ≤ nearestScale M ^ (-1/4 : ℝ) :=
          (Finset.mem_filter.mp hi).2.2
        have hF : nearestScale M ^ (-1/4 : ℝ) ≤ (M / 16) ^ (-1/4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hSize (by norm_num)
        have hNorm : ‖k i‖ ≤ (M / 16) ^ (-1/4 : ℝ) / c.length :=
          (le_div_iff₀ hLength).mpr (by simpa only [frequency, mul_comm] using h.trans hF)
        refine ((min_le_right 2 ‖k i‖).trans hNorm).trans_eq ?_
        have h16 : (16 : ℝ)^(-1/4 : ℝ) = ((16 : ℝ)^(1/4 : ℝ))⁻¹ := by
          rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
        dsimp only [V]
        rw [Real.div_rpow hM₀.le (by norm_num), h16, div_inv_eq_mul]
        ring
      have hFillEnergy : (∑ i ∈ filling, frequency c (k i)) ≤ K * M^(5/3 : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ filling)
          (fun i _ _ => frequency_nonneg c (k i))).trans
          (high_energy_le_power hThreshold hC hτ hHigh)
      have hFill : (∑ i ∈ filling, leg i) ≤ A * M^α := by
        have hF := response_moment_on_indices c k filling (by positivity) hFreq
        refine (hF.trans (mul_le_mul_of_nonneg_left hFillEnergy (by positivity))).trans_eq ?_
        dsimp only [A, α, β]
        rw [Real.mul_rpow (by positivity : 0 ≤ V) (by positivity : 0 ≤ M ^ (-1/4 : ℝ)),
          ← Real.rpow_mul hM₀.le]
        have hPower : M ^ (-1 / 4 * (8 / 15) : ℝ) * M ^ (5 / 3 : ℝ) =
            M ^ (23 / 15 : ℝ) := by rw [← Real.rpow_add hM₀]; norm_num
        rw [← hPower]
        ring
      obtain ⟨_, _, hHardCount, hPartnerCount, hMarkerCount, _, _, _, _, _, _, hTravel, _⟩ := hHigh
      have hHard : (∑ i ∈ hard, leg i) ≤ 8 * edge :=
        response_moment_on_finite_count k hard hHardCount.le
      have hPartner : (∑ i ∈ partners, leg i) ≤ 7 * edge :=
        response_moment_on_finite_count k partners
          (hPartnerCount.elim (fun he => he.trans_le (by decide)) Eq.le)
      have hMarker : (∑ i ∈ markers, leg i) ≤ 6 * edge :=
        response_moment_on_finite_count k markers
          (hMarkerCount.elim (fun he => he.trans_le (by decide)) Eq.le)
      have hRest : (∑ i ∈ rest, leg i) ≤ (6 * U) * R := by
        calc
          _ ≤ U * ∑ i ∈ rest, frequency c (k i) :=
            response_moment_on_indices c k rest (by norm_num) (fun j _ => min_le_left 2 ‖k j‖)
          _ ≤ U * (6 * R) := mul_le_mul_of_nonneg_left hTravel hU
          _ = _ := by ring
      have hUnion : (∑ i ∈ filling ∪ markers ∪ hard ∪ partners, leg i) ≤ A * M^α + 21 * edge := by
        have h₁ := sum_union_le leg hNonnegative (filling ∪ markers ∪ hard) partners
        have h₂ := sum_union_le leg hNonnegative (filling ∪ markers) hard
        have h₃ := sum_union_le leg hNonnegative filling markers
        linarith only [h₁, h₂, h₃, hFill, hMarker, hHard, hPartner]
      have hPow : M^α ≤ (4.2 : ℝ)^α * R^α := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4.2) hR₀]
        exact Real.rpow_le_rpow hM₀.le (hMass m hm) (by norm_num [α])
      change (∑ i, leg i) ≤ _
      rw [← (filling ∪ markers ∪ hard ∪ partners).sum_add_sum_compl leg]
      have h₁ := mul_le_mul_of_nonneg_left hPow hA
      have h₂ := mul_le_mul_of_nonneg_left hOne (by positivity : 0 ≤ 21 * edge)
      have h₃ := mul_le_mul_of_nonneg_left hRα (by positivity : 0 ≤ 6 * U)
      linarith only [hUnion, hRest, h₁, h₂, h₃]
  change (∑ i, responseRemovalLeg (insertMomenta c odd q k i)) ≤ _
  rw [Fin.sum_univ_add]
  simp only [insertMomenta, Fin.addCases_left, Fin.addCases_right]
  have hCarrier' := hCarrier.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 17 * edge) hOne)
  change (∑ i, responseRemovalLeg (k i)) ≤ _ at hResidual
  dsimp only [markedPolygonMomentCoefficient]
  change _ ≤ (6 * U + 38 * edge + A * (4.2 : ℝ)^α) * R^α
  linarith only [hCarrier', hResidual]

private theorem marked_moment_cut (c : Constants) (C₀ : ℝ) {x : Realized c}
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {S : QG.Scalar.Microscopic.RadialEmissionBank.PhysicalSources x}
        {E : QG.Scalar.Microscopic.RadialEmissionBank.FactorInputs S} (Y : QG.Scalar.Microscopic.OpeningOccupiedRestrictions.AdmittedEnclosure E),
        QG.Scalar.Integration.RegisteredEmission.PhysicalTuples x C₀ N Y.generators →
        ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (u : x.H.E) (side : Bool),
          let out := E.source.level 0 (j, side) u
          (responseMomentObservable.spectral FockRows).P (Iic (C * r j ^ (23/15 : ℝ))) out = out := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hr.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop C₀))
  filter_upwards [eventually_ge_atTop M] with N hN
  intro S E Y hTuples
  let p := QG.Scalar.Binding.radiusCalibration
  let U := (2 : ℝ) ^ (8/15 : ℝ) / c.length
  let C := markedPolygonMomentCoefficient c p + 9 * U
  have hκ := QG.Scalar.Binding.PressureFillingPriceChart.price_kappa_pos p true
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hMoment : 0 ≤ markedPolygonMomentCoefficient c p := by unfold markedPolygonMomentCoefficient; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  refine ⟨C, add_nonneg hMoment (mul_nonneg (by norm_num) hU), ?_⟩
  intro j u side
  let D := C * r j ^ (23/15 : ℝ)
  let P := (responseMomentObservable.spectral FockRows).P (Iic D)
  have hj := r_one_le j
  have hR₀ := zero_le_one.trans hj
  have hRα : r j ≤ r j ^ (23/15 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hj (by norm_num : (1 : ℝ) ≤ 23/15)
  change P (E.source.level 0 (j, side) u) = E.source.level 0 (j, side) u
  cases side with
  | true =>
    refine sub_eq_zero.mp (QG.Scalar.Integration.RegisteredEmission.admitted_level_zero Y (T := P - 1) 0 j ?_ u)
    intro z hz
    obtain ⟨hNj, s, _, _, A, initial, _, _, price, _, _, hs, hSetting, hEntry, hPrice, hτ, hResidual,
      hPlaced⟩ := hTuples 0 j z hz
    have hC₀ := hM j (hN.trans hNj)
    have hPrice' : price ≤ r s.1 ^ (1/10 : ℝ) := by
      rw [hs]
      exact hPrice.trans (max_le hC₀ le_rfl)
    have hPos : 0 < s.2.1 := by linarith only [hj, hSetting.1]
    have hSpacing : 0 ≤ spacing s := by unfold spacing length₂; positivity
    have hMass (i : ℕ) (hi : i ≤ initial) : mass s i ≤ 4.2 * r s.1 := by
      calc
        _ ≤ mass s initial := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hSpacing
        _ ≤ 2 * s.2.1 := hEntry
        _ ≤ _ := by rw [hs]; linarith only [hSetting.2]
    apply sub_eq_zero.mpr
    refine response_clipped_cut_fixes_inserted FockRows hF hPlaced.1 (fun odd => ?_)
    filter_upwards [placed_wave_support hResidual hPlaced odd] with row hRow
    intro hDom n
    filter_upwards [hRow hDom n] with k hk σ t q hWave
    have hBound := marked_emission_inserted_clipped_moment p hPrice' hτ hMass
      (hk σ t hWave).2 odd (A.momenta row)
    rw [hs] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) hU)) (Real.rpow_nonneg hR₀ _))
  | false =>
    rw [E.defectLevel]
    let z := (physicalLevels S false).level 0 j u
    change P z = z
    apply FockRows.ext
    intro n
    have hRead := energy_wave (c := c) (x := x) (emissionPrice false j) (emissionPrice false j + 1) n z
    have hEnergy := physicalLevel_energy S false 0 j u
    change x.F.energy.P (Icc (c.mass * emissionPrice false j) (c.mass * (emissionPrice false j + 1))) z = z at hEnergy
    rw [kineticBand, hEnergy] at hRead
    have hWave := response_clipped_cut_wave FockRows hF D n z
    rw [hF] at hRead hWave
    filter_upwards [hRead, hWave] with k hk hw
    change FockRows.wave n z k = (if Body.energy c k ∈ _ then FockRows.wave n z k else 0) at hk
    change FockRows.wave n (P z) k =
      (if responseMomentObservable.value n k ≤ D then FockRows.wave n z k else 0) at hw
    rw [hw]
    by_cases hMem : Body.energy c k ∈ Icc (emissionPrice false j) (emissionPrice false j + 1)
    · have hBound : Body.energy c k ≤ 9 * r j := by
        have he := hMem.2
        simp only [emissionPrice, Bool.false_eq_true, ite_false] at he
        linarith only [hj, he]
      have hClipped : responseMomentObservable.value n k ≤ U * Body.energy c k :=
        response_moment_on_indices c k Finset.univ (by norm_num) (fun l _ => min_le_left 2 ‖k l‖)
      have hD : responseMomentObservable.value n k ≤ D := calc
        _ ≤ U * (9 * r j) := hClipped.trans (mul_le_mul_of_nonneg_left hBound hU)
        _ = (9 * U) * r j := by ring
        _ ≤ (9 * U) * r j ^ (23/15 : ℝ) := mul_le_mul_of_nonneg_left hRα (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hMoment) (Real.rpow_nonneg hR₀ _)
      rw [ite_eq_left hD]
    · simp only [ite_eq_right hMem] at hk
      rw [hk]
      split_ifs <;> rfl

/-- At each sufficiently late opening floor, one clipped-moment cutoff
fixes both depth-zero source projections in every dyad. -/
theorem response_marked_moment_cut (c : Constants) (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {S : QG.Scalar.Microscopic.RadialEmissionBank.PhysicalSources (elementaryInputs c).witness}
        {E : QG.Scalar.Microscopic.RadialEmissionBank.FactorInputs S} (Y : QG.Scalar.Microscopic.OpeningOccupiedRestrictions.AdmittedEnclosure E),
        QG.Scalar.Integration.RegisteredEmission.PhysicalTuples (elementaryInputs c).witness C₀ N Y.generators →
        ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (u : completedHilbert.E) (side : Bool),
          let out := E.source.level 0 (j, side) u
          (responseMomentObservable.spectral completedSectors).P (Iic (C * r j ^ (23/15 : ℝ))) out = out :=
  marked_moment_cut c C₀ (x := (elementaryInputs c).witness) completedSectors rfl

end QG.Scalar.Fields
