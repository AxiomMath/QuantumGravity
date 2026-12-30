import QG.Scalar.Laboratory.Communication.Apertures.RadialTransfer
import QG.Scalar.Laboratory.Controls.LabFrameSynthesisAtDyad
import QG.Scalar.Laboratory.Controls.LabPacketEnergy
import QG.Scalar.Laboratory.Controls.LabPositionPacket
import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
import QG.Scalar.Laboratory.Controls.LabCloseColumns

/-! Sharp carrier momentum support and the true radial graph budget of
the actual projected synthesis. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal FourierTransform

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Spectral QG.Canonical.InstalledSupply
open private QG.Scalar.Laboratory.labPacket_continuous from QG.Scalar.Laboratory.Controls.LabCloseColumns
open private QG.Scalar.Laboratory.positionLeg_integrable from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private QG.Scalar.Laboratory.envelopeTransform_fourier from QG.Scalar.Laboratory.Controls.PacketEnvelopes

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {j : ℕ}

def packetRadialRadius (c : Constants) (E : Envelopes) (j : ℕ) (C : ℝ) : ℝ :=
  (c.hbar / c.length) * (40 * C / (E.ξ * physicalS j))

/-- Every physical envelope in the original stock contract gives a
valid scalar momentum amplitude. -/
theorem packetAmp_amplitude (c : Constants) (E : Envelopes) (j : ℕ) (i : Fin 40) :
    Amplitude (packetAmp c E j i) := by
  let f := positionLeg E j i
  let g := envelopeTransform (E.F i)
  let K := physicalS j * c.length
  let t := (physicalS j * side i * bandSlot j i) • axis 2
  have hK : K ≠ 0 := by
    dsimp [K, physicalS, Constants.length]
    positivity [c.gravity, c.quantum]
  have hF : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr (QG.Scalar.Laboratory.positionLeg_integrable E j i))]
    exact BoundedContinuousFunction.continuous _
  have hT : Continuous (envelopeTransform f) := by
    rw [show envelopeTransform f = (fun k => 𝓕 f ((2 * Real.pi)⁻¹ • k)) from
      funext (QG.Scalar.Laboratory.envelopeTransform_fourier f)]
    exact hF.comp (show Continuous (fun k : Space3 => (2 * Real.pi)⁻¹ • k) by fun_prop)
  have hG : HasCompactSupport g := (E.smooth i).2.2.2.1
  have hCompact : HasCompactSupport (fun k : Space3 => g (E.ξ • (K • k - t))) :=
    ((hG.comp_smul E.scale.ne').comp_homeomorph (Homeomorph.subRight t)).comp_smul hK
  refine ⟨fun a => ?_, .of_forall fun k => ?_⟩
  · have hCont : Continuous (fun k => packetAmp c E j i k a) := by
      by_cases h : a = sc
      · simp only [packetAmp, ite_eq_left h]
        exact continuous_const.mul (hT.comp
          (show Continuous (fun k : Space3 => (physicalS j * c.length) • k) by fun_prop))
      · simp only [packetAmp, ite_eq_right h]
        exact continuous_const
    apply hCont.memLp_of_hasCompactSupport
    apply hCompact.mono
    intro k hk
    contrapose! hk
    rw [Function.mem_support, not_ne_iff] at hk ⊢
    simp only [g, K, t] at hk
    simp [packetAmp, QG.Scalar.Laboratory.positionLeg_transform, QG.Scalar.Laboratory.packetShift, hk]
  · simp [Screen, packetAmp, sc, tt]

private theorem dimensionless_low_energy {R : ℝ} (hR : R < c.mass)
    {m : ℕ} (k : Shell m) (hk : (freeTotal c.hbar k).1 ≤ R) :
    (∀ i, c.length * ‖k i‖ < 1) ∧ (∑ i, c.length * ‖k i‖) ≤ 1 := by
  have hm : c.length * c.mass = c.hbar := by
    unfold Constants.length Constants.mass
    rw [← Real.sqrt_mul (mul_nonneg c.gravity.le c.quantum.le)]
    convert Real.sqrt_sq c.quantum.le using 1
    field_simp [c.gravity.ne']
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hSum : (∑ i, c.length * ‖k i‖) < 1 := by
    have hEnergy := hk.trans_lt hR
    rw [freeTotal_time, ← Finset.mul_sum] at hEnergy
    have hScaled := mul_lt_mul_of_pos_left hEnergy hL
    rw [mul_left_comm c.length c.hbar, hm] at hScaled
    rw [← Finset.mul_sum]
    exact (mul_lt_mul_iff_right₀ c.quantum).mp (by simpa only [mul_one] using hScaled)
  exact ⟨fun i => (Finset.single_le_sum
    (fun l _ => mul_nonneg hL.le (norm_nonneg (k l))) (Finset.mem_univ i)).trans_lt hSum, hSum.le⟩

private theorem low_wave_cuts {R : ℝ} {z : x.H.E}
    (hEnergy : x.F.energy.P (Iic R) z = z)
    (hCount : x.F.number.P (Iic ((j ^ 2 : ℕ) : ℝ)) z = z) (m : ℕ) :
    ∀ᵐ k : Shell m ∂volume, ∀ a, x.F.wave m z k a ≠ 0 →
      (freeTotal c.hbar k).1 ≤ R ∧ m ≤ j ^ 2 := by
  filter_upwards [(QG.Scalar.Laboratory.labEnergyCutoff_iff_wave x R z).mp hEnergy m,
    x.F.count (Iic ((j ^ 2 : ℕ) : ℝ)) measurableSet_Iic m z] with k hk hn a ha
  refine ⟨le_of_not_gt fun h => ha (congrFun (hk h) a), le_of_not_gt fun h => ?_⟩
  have hn' : (m : ℝ) ∉ Iic ((j ^ 2 : ℕ) : ℝ) := by
    exact (show ((j ^ 2 : ℕ) : ℝ) < (m : ℝ) by exact_mod_cast h).not_ge
  rw [hCount, ite_eq_right hn'] at hn
  exact ha (congrFun hn a)

private theorem labels_radialCut_commute (D : Labels x j) (R : ℝ) (v : x.H.E) :
    D.U (x.F.charge.P (radialBand R)ᶜ v) = x.F.charge.P (radialBand R)ᶜ (D.U v) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro n
  have hR := (measurable_radialBand R).compl
  filter_upwards [D.selects n (x.F.charge.P (radialBand R)ᶜ v), D.selects n v,
    x.F.particles _ hR n v, x.F.particles _ hR n (D.U v)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (D.U (x.F.charge.P (radialBand R)ᶜ v)) k =
    x.F.wave n (x.F.charge.P (radialBand R)ᶜ (D.U v)) k
  funext a
  rw [h₁ a, h₃, h₄]
  by_cases h : freeTotal c.hbar k ∈ (radialBand R)ᶜ
  · simpa only [ite_eq_left h] using (h₂ a).symm
  · by_cases hM : multiplier c j k a <;> simp [h, hM]

private theorem marked_packet_radius (E : Envelopes) {C R : ℝ} (hE : confined E C)
    {m : ℕ} (p : Forty) (k : Shell m) (hp : (∏ i, packetAmp c E j i (p i) sc) ≠ 0)
    (hk : ‖(freeTotal c.hbar k).2‖ ≤ R) :
    ‖(freeTotal c.hbar (Fin.append p k)).2‖ ≤ R + packetRadialRadius c E j C := by
  have hHigh := QG.Scalar.Laboratory.packet_totalMomentum_le_confined (j := j) E hE hp
  have hAppend : (freeTotal c.hbar (Fin.append p k)).2 =
      (freeTotal c.hbar p).2 + (freeTotal c.hbar k).2 := by
    simp only [freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [hAppend]
  exact (norm_add_le _ _).trans ((add_le_add hHigh hk).trans_eq (add_comm _ _))

private theorem insertion_radialCut (D : Labels x j) (E : Envelopes) {C R : ℝ}
    (hE : confined E C) (hj : 2 ≤ j) {v z : x.H.E}
    (hSelected : D.U v = v)
    (hEnergy : x.F.energy.P (Iic R) z = z)
    (hSector : ∀ m, ∀ᵐ p : Forty ∂volume,
      splitHigh x j (D.U v) p m =ᵐ[volume]
        (∏ i, packetAmp c E j i (p i) sc) • x.F.wave m z) :
    x.F.charge.P (radialBand (R + packetRadialRadius c E j C)) v = v := by
  let r := R + packetRadialRadius c E j C
  let vOut := x.F.charge.P (radialBand r)ᶜ v
  have hSelectOut : D.U vOut = vOut := by
    change D.U (x.F.charge.P (radialBand r)ᶜ v) = x.F.charge.P (radialBand r)ᶜ v
    rw [labels_radialCut_commute, hSelected]
  have hOut (m : ℕ) : ∀ᵐ p : Forty ∂volume, splitHigh x j (D.U vOut) p m =ᵐ[volume] 0 := by
    have hWave := Measure.ae_ae_of_ae_prod
      ((Scattering.fin_append_volume_preserving (V := Space3) 40 m).quasiMeasurePreserving.ae
        (x.F.particles _ (measurable_radialBand r).compl (40 + m) v))
    filter_upwards [hSector m, hWave] with p hp hWave
    filter_upwards [hp, hWave, (QG.Scalar.Laboratory.labEnergyCutoff_iff_wave x R z).mp hEnergy m]
      with k hk hWave hLow
    funext a
    by_cases hK : freeTotal c.hbar (Fin.append p k) ∈ radialBand r
    · have hKC : freeTotal c.hbar (Fin.append p k) ∉ (radialBand r)ᶜ := fun hn => hn hK
      simp [splitHigh, hSelectOut, vOut, hWave, hKC]
    · have hKC : freeTotal c.hbar (Fin.append p k) ∈ (radialBand r)ᶜ := hK
      have hProduct : ((∏ i, packetAmp c E j i (p i) sc) • x.F.wave m z k) a = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul]
        by_contra h
        obtain ⟨hP, hZ⟩ := mul_ne_zero_iff.mp h
        have hKLow : (freeTotal c.hbar k).1 ≤ R := le_of_not_gt fun h => hZ (congrFun (hLow h) a)
        exact hK (marked_packet_radius (j := j) E hE p k hP
          ((freeTotal_mem_cone c.quantum.le k).trans hKLow))
      have hRead := congrFun hk a
      rw [hSelected] at hRead
      simpa [splitHigh, hSelectOut, vOut, hWave, hKC, hProduct] using hRead
  have hMomentum (m : ℕ) : ∀ᵐ p ∂volume, x.F.wave m (D.momentum vOut p) =ᵐ[volume] 0 := by
    filter_upwards [(D.reads vOut).2.2 m, hOut m] with p hp hOut
    exact hp.trans hOut
  have hZero : D.momentum vOut =ᵐ[volume] 0 :=
    (ae_all_iff.mpr hMomentum).mono fun p hp => wave_eq_zero x.F _ hp
  have hNorm := QG.Scalar.Laboratory.labels_momentum_sq_eq_selected D vOut hj
  rw [hSelectOut, integral_eq_zero_of_ae] at hNorm
  · have hvOut : vOut = 0 := norm_eq_zero.mp (by nlinarith only [hNorm])
    apply (freeRadialCut_iff_wave r v).mpr
    intro n
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have hZeroWave : x.F.wave n vOut =ᵐ[volume] 0 := by
      rw [hvOut]
      simpa using S.wave_smul n 0 0
    filter_upwards [x.F.particles _ (measurable_radialBand r).compl n v, hZeroWave] with k hw hz hk
    rw [← show x.F.wave n vOut k = x.F.wave n v k from
      hw.trans (ite_eq_left (show freeTotal c.hbar k ∈ (radialBand r)ᶜ from hk.not_ge))]
    exact hz
  · filter_upwards [hZero] with p hp
    simp [hp]

/-- At a disjoint-band dyad the very same selected packet that realizes
the position synthesis has a joint momentum cut improved by cancellation
of the forty carriers. The low column retains its independent count cut. -/
theorem selectedPacketInsertion_radialCut (D : Labels x j) (E : Envelopes) {C R : ℝ}
    (hE : confined E C) (hj : 2 ≤ j) (hR : R < c.mass)
    (hRadius : R + packetRadialRadius c E j C ≤ c.mass)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    (z : x.H.E) (hEnergy : x.F.energy.P (Iic R) z = z)
    (hCount : x.F.number.P (Iic ((j ^ 2 : ℕ) : ℝ)) z = z) :
    ∃ v : x.H.E, highColumn D (fun X => packet E j X • z) v ∧
      x.F.charge.P (radialBand (R + packetRadialRadius c E j C)) v = v := by
  have hLow (m : ℕ) : QG.Scalar.Laboratory.PacketInsertionLowSupport c E j (x.F.wave m z) := by
    apply QG.Scalar.Laboratory.packetInsertionLowSupport_of_confined E hE
    filter_upwards [low_wave_cuts hEnergy hCount m] with k hk a ha
    obtain ⟨hEnergy, hCount⟩ := hk a ha
    obtain ⟨hEdge, hSum⟩ := dimensionless_low_energy hR k hEnergy
    exact ⟨hEdge, hSum, hCount, ((freeTotal_mem_cone c.quantum.le k).trans hEnergy).trans
      (le_sub_iff_add_le.mpr hRadius)⟩
  obtain ⟨v, hSelected, hSector⟩ := QG.Scalar.Laboratory.exists_selectedPacketInsertion D E z hj
    (packetAmp_amplitude c E j) hPacket hLow
  exact ⟨v, QG.Scalar.Laboratory.labels_packet_highColumn_of_splitHigh D E hj hSelected hSector,
    insertion_radialCut D E hE hj hSelected hEnergy hSector⟩

private theorem idealPacket_normSq_le (D : Labels x j) (E : Envelopes) (hj : 2 ≤ j)
    {v z : x.H.E} (hv : highColumn D (fun X => packet E j X • z) v) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal (‖z‖ ^ 2) := by
  have hZero : highColumn D (fun _ => (0 : x.H.E)) 0 := by
    refine ⟨MemLp.zero', fun _ => ?_⟩
    simp
  have hDiff := QG.Scalar.Laboratory.labHighColumn_diff D (fun v => (QG.Scalar.Laboratory.labels_atFrame_l2_le D v hj).1)
    (fun v => QG.Scalar.Laboratory.labels_atFrame_toLp_norm_le D v hj _) hv hZero
  simp only [sub_zero, norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)] at hDiff
  have hMeas : Measurable (fun X : Forty => ENNReal.ofReal (‖packet E j X‖ ^ 2)) :=
    ((QG.Scalar.Laboratory.labPacket_continuous E j).norm.pow 2).measurable.ennreal_ofReal
  have hMass : (∫⁻ X, ENNReal.ofReal (‖packet E j X‖ ^ 2)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (QG.Scalar.Laboratory.LabTriangle.PositionPacket.density_integrable E j)
      (ae_of_all _ fun _ => sq_nonneg _), QG.Scalar.Laboratory.LabTriangle.PositionPacket.normalized, ENNReal.ofReal_one]
  rwa [lintegral_mul_const _ hMeas, hMass, one_mul] at hDiff

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}

/-- Uniform true radial graph control on an actual family of synthesized
columns from a sharp-cut ideal column and the original position error. -/
theorem projectedRadialBudget_of_packet (U : Canonical.Timing.StockBand A j ε)
    {F : Factors x} (hA : Assigned x F) (hj : 2 ≤ j) {C R B η : ℝ}
    (hE : confined U.E C) (hR : R < c.mass)
    (hRadius₀ : 0 ≤ R + packetRadialRadius c U.E j C)
    (hRadius : R + packetRadialRadius c U.E j C ≤ c.mass)
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c U.E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    {u : ℕ → Forty → x.H.E} {z : ℕ → x.H.E}
    (hEnergy : ∀ i, x.F.energy.P (Iic R) (z i) = z i)
    (hCount : ∀ i, x.F.number.P (Iic ((j ^ 2 : ℕ) : ℝ)) (z i) = z i)
    (hMass : (∑' i, ENNReal.ofReal (‖z i‖ ^ 2)) ≤ ENNReal.ofReal (B ^ 2))
    (hη : 0 ≤ η)
    (hError : (∑' i, ∫⁻ X, ENNReal.ofReal (‖u i X - packet U.E j X • z i‖ ^ 2)) ≤ ENNReal.ofReal η) :
    ProjectedRadialBudget U u (2 * ((R + packetRadialRadius c U.E j C)^2 * B^2 + c.mass^2 * η)) := by
  let r := R + packetRadialRadius c U.E j C
  choose b' hb' hRadial using fun i => selectedPacketInsertion_radialCut U.labels U.E
    hE hj hR hRadius hPacket (z i) (hEnergy i) (hCount i)
  intro b hb
  have hIdealMass : (∑' i, ENNReal.ofReal (‖b' i‖ ^ 2)) ≤ ENNReal.ofReal (B ^ 2) :=
    (ENNReal.tsum_le_tsum fun i => idealPacket_normSq_le U.labels U.E hj (hb' i)).trans hMass
  have hDiff : (∑' i, ENNReal.ofReal (‖b i - b' i‖ ^ 2)) ≤ ENNReal.ofReal η :=
    (ENNReal.tsum_le_tsum fun i => QG.Scalar.Laboratory.labHighColumn_diff U.labels
      (fun v => (QG.Scalar.Laboratory.labels_atFrame_l2_le U.labels v hj).1)
      (fun v => QG.Scalar.Laboratory.labels_atFrame_toLp_norm_le U.labels v hj _) (hb i) (hb' i)).trans hError
  have hP : IsStarProjection U.P := ⟨U.support.2.1, U.support.1⟩
  have hIdeal (i : ℕ) : ∃ p, Graph (trueRadialMomentum x) (x.J (U.P (b' i))) p ∧
      ‖p‖ ≤ r * ‖b' i‖ := by
    have hProjected : x.F.charge.P (radialBand r) (U.P (b' i)) = U.P (b' i) := by
      rw [← clockProjection_radialCut, hRadial i]
    obtain ⟨p, hp, hb⟩ := trueRadialMomentum_of_assigned_freeSupport hA hRadius₀ hProjected
    have hNorm := (U.P.le_opNorm (b' i)).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)
    exact ⟨p, hp, hb.trans (mul_le_mul_of_nonneg_left hNorm hRadius₀)⟩
  choose p hp hpb using hIdeal
  choose e he heb using fun i => projected_trueRadialMomentum U hA (b i - b' i)
  refine ⟨fun i => p i + e i, fun i => ?_, ?_⟩
  · have h := graphMem.mpr ((trueRadialMomentum x).graph.add_mem (graphMem.mp (hp i))
      (graphMem.mp (he i)))
    have hInput : x.J (U.P (b' i)) + x.J (U.P (b i - b' i)) = x.J (U.P (b i)) := by
      simp only [map_sub]
      abel
    rwa [hInput] at h
  · have hPoint (i : ℕ) : ‖p i + e i‖^2 ≤
        2 * (r^2 * ‖b' i‖^2 + c.mass^2 * ‖b i - b' i‖^2) := by
      have hSum := (norm_add_le (p i) (e i)).trans (add_le_add (hpb i) (heb i))
      refine (pow_le_pow_left₀ (norm_nonneg _) hSum 2).trans ?_
      nlinarith only [sq_nonneg (r * ‖b' i‖ - c.mass * ‖b i - b' i‖)]
    calc
      _ ≤ ∑' i, ENNReal.ofReal (2 * (r^2 * ‖b' i‖^2 + c.mass^2 * ‖b i - b' i‖^2)) :=
        ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hPoint i)
      _ = 2 * (ENNReal.ofReal (r^2) * (∑' i, ENNReal.ofReal (‖b' i‖^2)) +
          ENNReal.ofReal (c.mass^2) * (∑' i, ENNReal.ofReal (‖b i - b' i‖^2))) := by
        simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ 2 * (ENNReal.ofReal (r^2) * ENNReal.ofReal (B^2) +
          ENNReal.ofReal (c.mass^2) * ENNReal.ofReal η) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hη), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- On the actual weighted position comparison, confinement and the
resolved Fourier width suffice for the carrier premises. -/
theorem projectedRadialBudget_of_weighted (U : Canonical.Timing.StockBand A j ε)
    {F : Factors x} (hA : Assigned x F) (hj : 2 ≤ j) {C R B η : ℝ}
    (hE : confined U.E C) (hR₀ : 0 ≤ R) (hR : R < c.mass)
    (hWidth : C / (U.E.ξ * physicalS j) < (j : ℝ) ^ (-3 : ℤ))
    (hRadius : R + packetRadialRadius c U.E j C ≤ c.mass)
    {f : ℕ → Forty → x.H.E} {z : ℕ → x.H.E}
    (hEnergy : ∀ i, x.F.energy.P (Iic R) (z i) = z i)
    (hCount : ∀ i, x.F.number.P (Iic ((j ^ 2 : ℕ) : ℝ)) (z i) = z i)
    (hMass : (∑' i, ENNReal.ofReal (‖z i‖ ^ 2)) ≤ ENNReal.ofReal (B ^ 2))
    (hη : 0 ≤ η)
    (hError : (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 * ‖f i X - z i‖ ^ 2)) ≤
      ENNReal.ofReal η) :
    ProjectedRadialBudget U (fun i X => packet U.E j X • f i X)
      (2 * ((R + packetRadialRadius c U.E j C)^2 * B^2 + c.mass^2 * η)) := by
  have hC : 0 ≤ C := (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans
    (hE (0 : Fin 40)).2
  have hH : 0 ≤ packetRadialRadius c U.E j C := by
    unfold packetRadialRadius physicalS Constants.length
    positivity [c.quantum, c.gravity, U.E.scale]
  have hPacket (i : Fin 40) (p : Space3) (hp : p ∈ tsupport (packetAmp c U.E j i)) :
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) := by
    have hSupport (k : Space3) (hk : k ∈ tsupport (envelopeTransform (U.E.F i))) : ‖k‖ ≤ C :=
      (by simpa only [Metric.mem_ball, dist_zero_right] using (hE i).1 hk : ‖k‖ < C).le
    exact (QG.Scalar.Laboratory.packetAmp_displacements U.E j i hSupport hp).1.trans_lt hWidth
  refine projectedRadialBudget_of_packet U hA hj hE hR (add_nonneg hR₀ hH) hRadius
    hPacket hEnergy hCount hMass hη ?_
  simpa only [← smul_sub, norm_smul, mul_pow] using hError

end QG.Scalar.Measurements.Laboratory
