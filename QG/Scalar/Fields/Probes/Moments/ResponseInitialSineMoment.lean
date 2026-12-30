import QG.Scalar.Fields.Probes.Moments.ResponseInitialSineCap
import QG.Scalar.Fields.Probes.Moments.ResponseMovingAttachedMoment
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement

/-! Clipped moment price on the actual inserted polygon tuples. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.BindingRanges (emissionPrice)
open QG.Canonical.BodyPlacement (bandLegs markerBand nearestScale partnerBand)

namespace QG.Scalar.Fields
open QG.Boson QG.Scalar.Microscopic QG.Recognition QG.Spectral
open RadialEmissionBank (PhysicalSources FactorInputs physicalLevel_energy)
open PhysicalPolygonRead (IsOccupied orderedWave chart_push_ae ordered_sampling)
open private clipped_leg_le from QG.Scalar.Fields.Probes.Moments.ResponseMovingAttachedMoment
open QG.Scalar.Binding.HardLarge
open private sum_union_le from QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell
open private nearest_ratio_le high_energy_le_power from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyUpper
open private energy_wave kineticBand from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyProjection
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

private theorem response_clipped_leg_cap (k : Space3) :
    responseRemovalLeg k ≤ (2 : ℝ) ^ (23/15 : ℝ) := by
  unfold responseRemovalLeg
  split
  · exact Real.rpow_le_rpow (norm_nonneg _) ‹‖k‖ ≤ 2› (by norm_num)
  · positivity

private theorem response_moment_on_indices (c : Constants) {n : ℕ} (k : Shell n)
    (I : Finset (Fin n)) {U : ℝ} (hU : 0 ≤ U) (h : ∀ j ∈ I, min 2 ‖k j‖ ≤ U) :
    (∑ j ∈ I, responseRemovalLeg (k j)) ≤
      U ^ (8/15 : ℝ) / c.length * ∑ j ∈ I, frequency c (k j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => clipped_leg_le c _ hU (h j hj)

private theorem response_moment_on_finite_count {n : ℕ} (k : Shell n)
    (I : Finset (Fin n)) {N : ℕ} (hN : I.card ≤ N) :
    (∑ j ∈ I, responseRemovalLeg (k j)) ≤ N * (2 : ℝ) ^ (23/15 : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ I, (2 : ℝ) ^ (23/15 : ℝ) := Finset.sum_le_sum fun j _ => response_clipped_leg_cap (k j)
    _ = I.card * (2 : ℝ) ^ (23/15 : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)

private def polygonMomentCoefficient (c : Constants) {b : Radius} (p : Body.Calibration b) : ℝ :=
  6 * ((2 : ℝ) ^ (8/15 : ℝ) / c.length) + 38 * (2 : ℝ) ^ (23/15 : ℝ) +
    (((16 : ℝ) ^ (1/4 : ℝ) / c.length) ^ (8/15 : ℝ) / c.length *
      (16 * (Body.kappa p true) ^ (-8/3 : ℝ) + 28)) * (2.1 : ℝ) ^ (23/15 : ℝ)

/-- The selected residual tests and the actual inserted carrier give an
order-23/15 clipped sum on the original tuple. The high-branch filling
uses its mass-specific energy cap together with the small individual legs. -/
theorem response_emission_inserted_clipped_moment
    {c : Constants} {b : Radius} (p : Body.Calibration b) {s : IdleLaw.Setting}
    {τ C e : ℝ} {initial n : ℕ} {k : Shell n} {σ : Spins n}
    (hC : C ≤ r s.1 ^ (1/10 : ℝ)) (hτ : τ ≤ 1/2048)
    (hMass : ∀ j ≤ initial, mass s j ≤ 2.1 * r s.1)
    (hAllowed : EmissionRest.Allowed c p s initial e τ C k σ)
    (odd : Bool) (q : CarrierMomenta) :
    responseMomentObservable.value (16 + scalarCount odd + n) (insertMomenta c odd q k) ≤
      polygonMomentCoefficient c p * r s.1 ^ (23/15 : ℝ) := by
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
      (6 * U + 21 * edge + A * (2.1 : ℝ)^α) * R^α := by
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
              have hExtra : 0 ≤ A * (2.1 : ℝ)^α := by positivity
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
      have hPow : M^α ≤ (2.1 : ℝ)^α * R^α := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2.1) hR₀]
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
  dsimp only [polygonMomentCoefficient]
  change _ ≤ (6 * U + 38 * edge + A * (2.1 : ℝ)^α) * R^α
  linarith only [hCarrier', hResidual]

private theorem response_clipped_cut_wave {c : Constants} {x : Realized c}
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar) (D : ℝ)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k : Shell n ∂volume,
      x.F.wave n ((responseMomentObservable.spectral FockRows).P (Iic D) v) k =
        if responseMomentObservable.value n k ≤ D then x.F.wave n v k else 0 := by
  classical
  rw [hF, ← boundedInd _ (measurableSet_Iic (a := D))]
  filter_upwards [responseMomentObservable.spectral_bounded FockRows
    (indBB (measurableSet_Iic (a := D))) n v] with k hk
  change FockRows.wave n _ k = if responseMomentObservable.value n k ≤ D then FockRows.wave n v k else 0
  rw [hk]
  by_cases he : responseMomentObservable.value n k ≤ D <;> simp [ind, he]

private theorem response_clipped_cut_fixes_inserted {c : Constants} {x : Realized c}
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
    {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} {v : x.H.E} (hOcc : IsOccupied A v) {D : ℝ}
    (bounds : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        let q := insertMomenta c odd (A.momenta a) k
        x.F.wave (16 + scalarCount odd + n) v q (insertSpins odd t σ) ≠ 0 →
        responseMomentObservable.value _ q ≤ D) :
    (responseMomentObservable.spectral FockRows).P (Iic D) v = v := by
  let P := (responseMomentObservable.spectral FockRows).P (Iic D)
  have hOccP : IsOccupied A (P v) := by
    intro n
    filter_upwards [hOcc n, response_clipped_cut_wave FockRows hF D n v] with k hk hw σ hn
    apply hk σ
    intro he
    apply hn
    rw [hw]
    split_ifs
    · exact he
    · rfl
  apply PhysicalPolygonReconstruction.determines A _ _ hOccP hOcc
  intro odd
  let T := A.momenta '' A.domain odd
  have hCap : ∀ᵐ q ∂(momenta odd).restrict T, ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
      let w := insertMomenta c odd q k
      x.F.wave (16 + scalarCount odd + n) v w (insertSpins odd t σ) ≠ 0 →
        responseMomentObservable.value _ w ≤ D := by
    filter_upwards [chart_push_ae A (bounds odd), ae_restrict_mem (A.measurable odd).1]
      with q hq hMem
    have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hMem
    intro n
    simpa only [hr] using hq n
  have hSamples (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n T).ae
      (response_clipped_cut_wave FockRows hF D (16 + scalarCount odd + n) v))
  filter_upwards [hCap, ae_all_iff.mpr hSamples] with q hq hs
  intro n
  filter_upwards [hq n, hs n] with k hk hw σ t
  unfold orderedWave
  rw [hw]
  split_ifs with he
  · rfl
  · exact (not_ne_iff.mp (fun hn => he (hk σ t hn))).symm

/-- The two installed depth-zero heads fix the completed second
column, including the reserve applied to the defect root. -/
theorem response_initial_second_fixed_of_shifts
    {c : Constants} {x : Realized c} {f : Factors x}
    {S : PhysicalSources x} {E : FactorInputs S}
    (clock : PhysicalClockFactor.Inputs E f) (shifts : PhysicalClockFactor.ShiftInputs clock)
    (j : ℕ) (v : x.H.E) :
    PhysicalSecondColumns.dyad E j ((clock.defect j).second v) = (clock.defect j).second v := by
  let D := clock.defect j
  let A := E.source.level 0 (j, true)
  let R := E.source.level 0 (j, false)
  have hA : A * D.admitted = D.admitted := shifts.clockHead j
  have hR : R * (D.reserve * D.root) = D.reserve * D.root := by
    change E.source.level 0 (j, false) * (D.reserve * D.root) = D.reserve * D.root
    rw [shifts.defectHead, mul_assoc, ← mul_assoc (D.reserve.adjoint), D.reserveSource,
      D.root_supported.2]
  have hAR : A * R = 0 := E.source.apart (i := (0, (j, true))) (j := (0, (j, false))) (by simp)
  have hRA : R * A = 0 := E.source.apart (i := (0, (j, false))) (j := (0, (j, true))) (by simp)
  have hAcrossReserve : A * (D.reserve * D.root) = 0 := by
    rw [← hR, ← mul_assoc, hAR, zero_mul]
  have hAcrossAdmitted : R * D.admitted = 0 := by
    rw [← hA, ← mul_assoc, hRA, zero_mul]
  have h : (A + R) * D.second = D.second := by
    rw [DefectData.second, add_mul, mul_add A, mul_add R, hA, hAcrossReserve,
      hAcrossAdmitted, hR, add_zero, zero_add]
  exact DFunLike.congr_fun h v

/-- The same clipped moment cut fixes the admitted and reserve
parts of each depth-zero sine column. -/
theorem response_initial_sine_component_moment_support
    {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (u : x.H.E) (side : Bool),
      let E := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
      let out := E.source.level 0 (j, side) u
      (responseMomentObservable.spectral FockRows).P (Iic (C * r j ^ (23/15 : ℝ))) out = out := by
  classical
  let E := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
  let banks := PhysicalSelectedEmissionCopies.bank A G windows S actions
  let copies := PhysicalPolygonCopyShift.copies A G windows
  let U := (2 : ℝ) ^ (8/15 : ℝ) / c.length
  let C := polygonMomentCoefficient c p + 9 * U
  have hκ := QG.Scalar.Binding.PressureFillingPriceChart.price_kappa_pos p true
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hMoment : 0 ≤ polygonMomentCoefficient c p := by unfold polygonMomentCoefficient; positivity
  have hC : 0 ≤ C := by dsimp [C, U]; positivity
  refine ⟨C, hC, ?_⟩
  intro j u
  let D := C * r j ^ (23/15 : ℝ)
  let P := (responseMomentObservable.spectral FockRows).P (Iic D)
  have hr := r_one_le j
  have hr' : r j ≤ r j ^ (23/15 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr
      (show (1 : ℝ) ≤ 23/15 by norm_num)
  have hAdmitted (v : x.H.E) : P (E.source.level 0 (j, true) v) = E.source.level 0 (j, true) v := by
    change P (PhysicalAdmittedDepths.level copies 0 j v) = PhysicalAdmittedDepths.level copies 0 j v
    let Q := P - (1 : Op x.H)
    have hSpan : PhysicalAdmittedDepths.space copies 0 j ≤ Q.toLinearMap.ker := by
      apply Submodule.topologicalClosure_minimal _ _ Q.isClosed_ker
      apply Submodule.span_le.mpr
      rintro z ⟨s, hKey, hz⟩
      obtain ⟨g, hg, _, _, _, hPlaced⟩ := hz
      apply sub_eq_zero.mpr
      refine response_clipped_cut_fixes_inserted FockRows hF hPlaced.1 (fun odd => ?_)
      filter_upwards [placed_wave_support hg hPlaced odd] with a ha
      intro hDom n
      filter_upwards [ha hDom n] with k hk σ t q hWave
      have hBounds := QG.Scalar.Binding.SharpEntry.bounds_of_dyad_ge_five A.table
        ((by decide : (5 : ℕ) ≤ 25).trans (PhysicalStationaryBodyHeight.live_dyad_floor A s)) s rfl
      have hMass (i : ℕ) (hi : i ≤ (A.table.atKey s).initial) : mass s.val i ≤ 2.1 * r s.val.1 :=
        (hBounds.2 i hi).trans s.property.2.1.2
      have hRow := response_emission_inserted_clipped_moment p (windows s).bodyBound
        (G s).bodies.range.2.2 hMass (hk σ t hWave).2 odd ((A.table.atKey s).polygonChart.momenta a)
      rw [hKey] at hRow
      exact hRow.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by dsimp [U]; positivity))
        (Real.rpow_nonneg (zero_le_one.trans hr) _))
    exact sub_eq_zero.mp (hSpan (Submodule.starProjection_apply_mem _ v))
  have hReserve (v : x.H.E) : P (E.source.level 0 (j, false) v) = E.source.level 0 (j, false) v := by
    rw [E.defectLevel]
    let z := (RadialEmissionBank.physicalLevels banks false).level 0 j v
    change P z = z
    apply FockRows.ext
    intro n
    have hRead := energy_wave (c := c) (x := x) (emissionPrice false j) (emissionPrice false j + 1) n z
    have hEnergy := physicalLevel_energy banks false 0 j v
    change x.F.energy.P (Icc (c.mass * emissionPrice false j)
      (c.mass * (emissionPrice false j + 1))) z = z at hEnergy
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
        linarith only [hr, he]
      have hClipped : responseMomentObservable.value n k ≤ U * Body.energy c k :=
        response_moment_on_indices c k Finset.univ (by norm_num) (fun l _ => min_le_left 2 ‖k l‖)
      have hD : responseMomentObservable.value n k ≤ D := calc
        _ ≤ U * (9 * r j) := hClipped.trans (mul_le_mul_of_nonneg_left hBound (by dsimp [U]; positivity))
        _ = (9 * U) * r j := by ring
        _ ≤ (9 * U) * r j ^ (23/15 : ℝ) := mul_le_mul_of_nonneg_left hr' (by dsimp [U]; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hMoment)
          (Real.rpow_nonneg (zero_le_one.trans hr) _)
      rw [ite_eq_left hD]
    · simp only [ite_eq_right hMem] at hk
      rw [hk]
      split_ifs <;> rfl
  intro side
  cases side
  · exact hReserve u
  · exact hAdmitted u

/-- The entire completed sine column lies below the same clipped moment
cut because the two original depth-zero projections sum to the column. -/
theorem response_selected_initial_sine_moment_support
    {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
    (clock : PhysicalClockFactor.Inputs (PhysicalSelectedEmissionCopies.factorInputs
      A G windows S actions) f)
    (hSecond : ∀ j v, PhysicalSecondColumns.dyad
      (PhysicalSelectedEmissionCopies.factorInputs A G windows S actions) j
      ((clock.defect j).second v) = (clock.defect j).second v) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (u : x.H.E),
      let out := response_initialClockColumn clock u (j, true)
      (responseMomentObservable.spectral FockRows).P (Iic (C * r j ^ (23/15 : ℝ))) out = out := by
  obtain ⟨C, hC, hComponent⟩ :=
    response_initial_sine_component_moment_support FockRows hF A G windows S actions
  refine ⟨C, hC, ?_⟩
  intro j u out
  let E := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
  let P := (responseMomentObservable.spectral FockRows).P (Iic (C * r j ^ (23/15 : ℝ)))
  let z := (clock.defect j).second (PhysicalClockFactor.sine clock j u)
  change P z = z
  have hSum : E.source.level 0 (j, true) z + E.source.level 0 (j, false) z = z :=
    hSecond j (PhysicalClockFactor.sine clock j u)
  calc
    _ = P (E.source.level 0 (j, true) z + E.source.level 0 (j, false) z) := congrArg P hSum.symm
    _ = _ := by rw [map_add, hComponent j z true, hComponent j z false, hSum]

private theorem response_initial_mixed_price_of_caps
    {c : Constants} {x : Realized c} (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    {ι : Type} (column : ℕ → ι → x.H.E)
    (hCap : ∀ j u, ∀ᵐ e ∂x.F.energy.law (column j u), e ≤ K * r j ^ (5/3 : ℝ))
    (hMoment : ∀ j u, (responseMomentObservable.spectral FockRows).P (Iic (M * r j ^ (23/15 : ℝ)))
      (column j u) = column j u) :
    ∃ C ≥ (1 : ℝ), ∀ (j : ℕ) (u : ι),
      let out := column j u
      let price := C * r j ^ (23/15 : ℝ)
      ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ ≤ price * ‖out‖ ∧ ‖m‖ ≤ price * ‖out‖ := by
  let H := (1 + K) ^ (1/2 : ℝ)
  let C := 1 + H + M
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨C, by dsimp [C]; linarith only [hH, hM], ?_⟩
  intro j u out price
  let α : ℝ := 23/15
  let E := (FockRows.fock c.hbar).energy
  have hr := r_one_le j
  have hr₀ := zero_le_one.trans hr
  have hR : 1 ≤ r j ^ α := Real.one_le_rpow hr (by norm_num [α])
  have hScale : 1 ≤ r j ^ (5/3 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hPos : E.nonnegative := (FockRows.energyScale c.quantum).nonnegative
  have hCap' : ∀ᵐ e ∂E.law out, e ≤ K * r j ^ (5/3 : ℝ) := by
    simpa only [E, hF] using (hCap j u)
  have hDom : ∀ᵐ e ∂E.law out,
      ‖powerSymbol (1/2) e‖ ≤ (H * r j ^ α) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hCap', positiveAE hPos out] with e he he₀
    rw [Pi.one_apply, norm_one, mul_one, powerSymbol, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc
      _ ≤ ((1 + K) * r j ^ (5/3 : ℝ)) ^ (1/2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by rw [add_mul, one_mul]; linarith) (by norm_num)
      _ = H * r j ^ (5/6 : ℝ) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 1 + K) (by positivity : 0 ≤ r j ^ (5/3 : ℝ)),
          ← Real.rpow_mul hr₀, show (5/3 : ℝ) * (1/2) = 5/6 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num [α])) hH
  obtain ⟨z, hz, hzn⟩ := graphOfDomination (powerMeas (1/2)) bbOne.1 (graphOne E out)
    (by positivity) hDom
  have hRows : ∀ n, ∀ᵐ k ∂volume,
      responseMomentObservable.value n k ≤ M * r j ^ α ∨ FockRows.wave n out k = 0 := by
    intro n
    have hw := response_clipped_cut_wave FockRows hF (M * r j ^ α) n out
    rw [hMoment j u, hF] at hw
    filter_upwards [hw] with k hk
    change FockRows.wave n out k =
      (if responseMomentObservable.value n k ≤ M * r j ^ α then FockRows.wave n out k else 0) at hk
    by_cases hd : responseMomentObservable.value n k ≤ M * r j ^ α
    · exact Or.inl hd
    · exact Or.inr (by simpa only [ite_eq_right hd] using hk)
  obtain ⟨m, hm, hmn⟩ := response_momentGraph_of_support FockRows 2 out hRows
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1 + M * r j ^ α)] at hmn
  refine ⟨z, m, hz, hm, hzn.trans ?_, hmn.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hM]) (by positivity)) (norm_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change 1 + M * r j ^ α ≤ C * r j ^ α
    dsimp only [C]
    have h := mul_nonneg hH (Real.rpow_nonneg hr₀ α)
    linarith only [hR, h]

/-- Both graphs of the literal completed sine coefficient at price r.
The constant depends on the fixed physical calibration but is uniform
in the dyad, the sector and the incoming vector. -/
theorem response_selected_initial_sine_mixed_price
    {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
    (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
    (clock : PhysicalClockFactor.Inputs (PhysicalSelectedEmissionCopies.factorInputs
      A G windows S actions) f)
    (hSecond : ∀ j v, PhysicalSecondColumns.dyad
      (PhysicalSelectedEmissionCopies.factorInputs A G windows S actions) j
      ((clock.defect j).second v) = (clock.defect j).second v) :
    ∃ C ≥ (1 : ℝ), ∀ (j : ℕ) (u : x.H.E),
      let out := response_initialClockColumn clock u (j, true)
      let price := C * r j ^ (23/15 : ℝ)
      ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ ≤ price * ‖out‖ ∧ ‖m‖ ≤ price * ‖out‖ := by
  obtain ⟨K, hK, hCap⟩ := response_selected_initial_sine_cap A G windows S actions clock hSecond
  obtain ⟨M, hM, hMoment⟩ :=
    response_selected_initial_sine_moment_support FockRows hF A G windows S actions clock hSecond
  exact response_initial_mixed_price_of_caps FockRows hF hK hM _ (fun j u => (hCap j u).2.2) hMoment

end QG.Scalar.Fields
