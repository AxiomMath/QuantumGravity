import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergy
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments

/-! The raw physical energy insertion when the incident radius pays for the displaced centre. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private softBand_cap_power from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBand
open private softEnergy_capped_raw softEnergy_transfer from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergy

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softEnergy_small_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m) (n : ℕ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/100) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {y : Amp},
      SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(91/100 : ℝ) →
      1 + L^2 * normAmp y^2 ≤ R*L^η →
      ∀ {v : x.H.E}, boundedEnergy x R v →
      x.F.energy.graphBound n (S.scaling L (S.displacement (L • toAmp c y) v)) (K * ‖v‖) := by
  obtain ⟨C, hC, hDisp⟩ := softBall_displacement (c := c) S n
  refine ⟨2^n*(1+C*2^n), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), softLabel_radius c M hM (n+2) hη] with L hL hLabel
  intro y hy hY ha R hR hRtop hd v hv
  let d := 1 + L^2 * normAmp y^2
  let g := L • toAmp c y
  let ρ := 2*R*L^(2*η)
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_le_one.trans hR
  have hLη : 1 ≤ L^(2*η) := Real.one_le_rpow hL (by positivity)
  have hCap : 1+R ≤ ρ := (by linarith : 1+R ≤ 2*R).trans
    (le_mul_of_one_le_right (by positivity) hLη)
  have hρ : 1 ≤ ρ := (le_add_of_nonneg_right hR₀).trans hCap
  have hρUpper : ρ ≤ 2*L := by
    calc
      _ ≤ 2 * L^(91/100 : ℝ) * L^(2*η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRtop (by norm_num)) (by positivity)
      _ = 2 * L^(91/100 + 2*η) := by rw [mul_assoc, ← Real.rpow_add hL₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hL (by linarith : (91/100 : ℝ) + 2*η ≤ 1)) (by norm_num)
  have hdW : d*L^η ≤ ρ := by
    calc
      _ ≤ (R*L^η)*L^η := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = R*L^(2*η) := by rw [mul_assoc, two_mul, Real.rpow_add hL₀]
      _ ≤ _ := by dsimp only [ρ]; gcongr; linarith
  have hdρ := (le_mul_of_one_le_right (show 0 ≤ d by dsimp only [d]; positivity)
    (Real.one_le_rpow hL hη.le)).trans hdW
  obtain ⟨hg, hdPair, hw, hwN⟩ := hLabel hy hY ha
  have hTop := softBand_cap_power hR₀ hCap n hv
  rw [hF] at hTop ⊢
  obtain ⟨w, hwGraph, hwNorm⟩ := (hDisp hρ hg (hdPair.trans_le hdρ) hw
    (hwN.trans (Real.sqrt_le_sqrt hdW)) le_rfl hTop).1
  obtain ⟨z,hz,hzN⟩ := outgoing_scaling_absorbs_moment (c := c) S hL₀ n hwGraph
  refine ⟨z,hz,hzN.trans ?_⟩
  simp only [LinearIsometryEquiv.norm_map, Real.rpow_natCast]
  calc
    _ ≤ 2^n * (‖v‖ + L⁻¹^n*(C*‖v‖*ρ^n)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hwNorm (by positivity)) _) (by positivity)
    _ = (2^n*(1+C*(ρ/L)^n))*‖v‖ := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ _ := by
      have hRatio : ρ/L ≤ 2 := (div_le_iff₀ hL₀).mpr hρUpper
      gcongr

/-- The raw energy defect on the smaller displaced range pays the physical
one-leg cap `R*L^(-1+2*η)`, plus a rapid remainder. -/
theorem softEnergy_radial_small (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1)
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    {η loss : ℝ} (hη : 0 < η) (hη' : η ≤ 1/100) (hLoss : 0 < loss) (hLoss' : loss < 1)
    (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {y : Amp},
      SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(91/100 : ℝ) →
      1 + L^2 * normAmp y^2 ≤ R*L^η →
      ∀ {v : x.H.E}, boundedEnergy x R v →
      let z := S.scaling L (S.displacement (L • toAmp c y) v)
      ∃ u e, Graph x.F.energy.operator z u ∧
        Graph x.F.energy.operator (f.radial z) (f.radial u + e) ∧
        ‖e‖ ≤ K * ((R*L^(-1+2*η))^(3-loss) + L^(-(j : ℝ))) * ‖v‖ := by
  let q := 2*j+2
  obtain ⟨δ,hδ,hδ',K₀,hK₀,hRaw⟩ := softRadial_energy R₀ S hF hControl hLower hUpper j hLoss hLoss'
  obtain ⟨n, hn⟩ := exists_nat_ge ((q : ℝ)/δ)
  have hn' : (q : ℝ) ≤ δ*(n : ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hn
  obtain ⟨C,hC,hTransfer⟩ := softEnergy_transfer f.radial hOrder
  obtain ⟨A,_,hA,hLabel⟩ := softLabel_effectiveSize c M hM
  obtain ⟨C₂,hC₂,hPower₂⟩ := softEnergy_small_power S hF M hM 2 hη hη'
  obtain ⟨Cₙ,hCₙ,hPowerₙ⟩ := softEnergy_small_power S hF M hM n hη hη'
  have hMass := planck_pos c
  let B := (1+c.mass)^2
  let G := c.mass^(-(n : ℝ))*Cₙ
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  let K₁ := C * Real.sqrt ((1+G)*(C₂+B))
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  refine ⟨K₀+K₁, add_nonneg hK₀ hK₁, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hRaw, softLabel_maximum M,
    softLeg_highLeg S hF (show 0 < 2*η by positivity) A hA q, hPower₂, hPowerₙ]
    with L hL hRaw hMax hLeg hPower₂ hPowerₙ
  intro y hy hY ha R hR hRtop hd v hv z
  let E := x.F.energy
  let g := L • toAmp c y
  let d := 1 + L^2 * normAmp y^2
  let h := R * L^(-1+2*η)
  let D := c.mass * L^δ
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_le_one.trans hR
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨hPair,hWeights,_⟩ := hLabel L hL y hy hY ha
  have hg : Amplitude g := line_valid ha L
  have hPair' : 1+(pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re = d := hPair
  have hw (m : ℕ) : Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
      normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L := by
    rw [← hPair']
    exact ⟨(hWeights m).2.1, (hWeights m).2.2.2⟩
  let P := E.P (Iic D)
  have hH : L^(2*η) ≤ R*L^(2*η) := le_mul_of_one_le_left (by positivity) hR
  have hIncident := boundedEnergy_mono (le_mul_of_one_le_right hR₀
    (Real.one_le_rpow hL (by positivity : 0 ≤ 2*η))) hv
  obtain ⟨w,hwDist,hwNorm,hwLeg⟩ := hLeg hH (hMax hY : d ≤ L^(3:ℝ)) hg hw hIncident
  let a := P (S.scaling L w)
  have hScale : x.F.scaling L = S.scaling L := by rw [hF]; rfl
  have hh : h = (R*L^(2*η))/L := by
    dsimp only [h]
    rw [mul_div_assoc, ← Real.rpow_sub_one hL₀.ne']
    congr 2
    ring
  have haLeg : RareReturnLegCap x h a := by
    have hScaled := softLeg_scale hL₀ hwLeg
    rw [hScale, ← hh] at hScaled
    exact hScaled.projection measurableSet_Iic
  have hh₀ : 0 ≤ h := by dsimp only [h]; positivity
  have hhL : h ≤ L^(-(1/16 : ℝ)) := by
    calc
      _ ≤ L^(91/100 : ℝ) * L^(-1+2*η) := mul_le_mul_of_nonneg_right hRtop (by positivity)
      _ = L^(91/100 + (-1+2*η)) := (Real.rpow_add hL₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have haCap : boundedEnergy x D a := by
    change (P * P) (S.scaling L w) = a
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have haNorm : ‖a‖ ≤ ‖v‖ := by
    have hP := response_projection_contract E (measurableSet_Iic (a := D)) (S.scaling L w)
    simpa only [LinearIsometryEquiv.norm_map, hwNorm] using hP
  have hDist : ‖z-S.scaling L w‖ ≤ L^(-(q : ℝ))*‖v‖ := by
    change ‖S.scaling L (S.displacement g v)-S.scaling L w‖ ≤ _
    rwa [← map_sub, LinearIsometryEquiv.norm_map]
  have hz₂ := hPower₂ hy hY ha hR hRtop hd hv
  obtain ⟨wₙ,hwₙ,hwₙN⟩ := hPowerₙ hy hY ha hR hRtop hd hv
  have hTail : ‖E.P (Ioi D) z‖ ≤ G * L^(-(q : ℝ)) * ‖v‖ := by
    have hConst : (1+D)^(-(n : ℝ)) ≤ c.mass^(-(n : ℝ)) * L^(-(q : ℝ)) := calc
      _ ≤ D^(-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hD (by linarith) (by simp)
      _ = c.mass^(-(n : ℝ)) * L^(δ * -(n : ℝ)) := by
        dsimp only [D]
        rw [Real.mul_rpow hMass.le (by positivity), ← Real.rpow_mul hL₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)
    refine (softFlight_high_tail E (Nat.cast_nonneg _) hD.le hwₙ).trans ?_
    exact (mul_le_mul hConst hwₙN (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [G]; ring)
  have hNear : ‖z-a‖ ≤ (1+G) * L^(-(q : ℝ)) * ‖v‖ := by
    have hSplit : P z + E.P (Ioi D) z = z := by
      simpa only [P, compl_Iic] using response_projection_complement (Iic D) measurableSet_Iic z
    have hDiff : z-P z = E.P (Ioi D) z := sub_eq_iff_eq_add.mpr (by rw [add_comm, hSplit])
    have he : z-a = E.P (Ioi D) z + P (z-S.scaling L w) := by rw [← hDiff, map_sub]; abel
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add hTail
      ((response_projection_contract E measurableSet_Iic _).trans hDist))).trans_eq (by ring)
  obtain ⟨aE,haE⟩ := softEnergy_capped_raw hD haCap
  obtain ⟨e,he,heN⟩ := hRaw h hh₀ hhL haLeg haCap haE
  have ha₂ : x.F.energy.graphBound 2 a (B*L^2*‖v‖) := by
    have hCeil : 1+D ≤ (1+c.mass)*L := by
      have hδ₁ : δ ≤ 1 := hδ'.trans (by norm_num)
      have hLδ : L^δ ≤ L := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL hδ₁
      rw [add_mul, one_mul]
      exact add_le_add hL (mul_le_mul_of_nonneg_left hLδ hMass.le)
    obtain ⟨b,hb,hbN⟩ := softBand_cap_power hD.le hCeil 2 haCap
    exact ⟨b,hb,(hbN.trans (mul_le_mul_of_nonneg_right haNorm (by positivity))).trans_eq
      (by dsimp only [B]; ring)⟩
  have hz₂' : x.F.energy.graphBound 2 z (C₂*L^2*‖v‖) := by
    obtain ⟨b,hb,hbN⟩ := hz₂
    exact ⟨b,hb,hbN.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC₂ (one_le_pow₀ hL)) (norm_nonneg _))⟩
  obtain ⟨u,r,hu,hr,hrN⟩ := hTransfer haE he hz₂' ha₂ hNear
  refine ⟨u,r,hu,hr,hrN.trans ?_⟩
  have hRoot : Real.sqrt (((1+G)*L^(-(q : ℝ))*‖v‖) * (C₂*L^2*‖v‖ + B*L^2*‖v‖)) =
      Real.sqrt ((1+G)*(C₂+B)) * L^(-(j : ℝ)) * ‖v‖ := by
    have hCancel : L^(-(q : ℝ)) * L^2 = (L^(-(j : ℝ)))^2 := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL₀,
        ← Real.rpow_natCast (L^(-(j : ℝ))) 2, ← Real.rpow_mul hL₀.le]
      congr 1
      dsimp only [q]
      push_cast
      ring
    calc
      _ = Real.sqrt ((1+G)*(C₂+B) * (L^(-(q : ℝ))*L^2) * ‖v‖^2) := by congr 1; ring
      _ = _ := by rw [hCancel, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [hRoot]
  have hDefect : ‖e‖ ≤ K₀*(h^(3-loss)+L^(-(j : ℝ)))*‖v‖ :=
    heN.trans (mul_le_mul_of_nonneg_left haNorm (by positivity))
  have hRate : L^(-(j : ℝ)) ≤ h^(3-loss)+L^(-(j : ℝ)) :=
    le_add_of_nonneg_left (Real.rpow_nonneg hh₀ _)
  have hTransferPrice : C * (Real.sqrt ((1+G)*(C₂+B)) * L^(-(j : ℝ)) * ‖v‖) ≤
      K₁*(h^(3-loss)+L^(-(j : ℝ)))*‖v‖ := by
    calc
      _ = K₁ * L^(-(j : ℝ)) * ‖v‖ := by dsimp only [K₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRate hK₁) (norm_nonneg _)
  exact (add_le_add hDefect hTransferPrice).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
