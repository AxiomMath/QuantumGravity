import QG.Scalar.Laboratory.Communication.Apertures.PacketMap
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberOrbitGraph
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! A carrier insertion has exact number charge forty. The resulting
shifted-number price is uniform in stage, width and position modulation. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Spectral
open Geometry.PhysicalFractionNumberPhase Geometry.PhysicalNumberOrbitGraph

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ} {S : Sectors x.H}
  {T : x.H.E →L[ℂ] FrameSpace x.H}

private theorem bandScalar_phase (c : Constants) (j : ℕ) (t : ℝ) (h : Amp) (X : Forty) :
    bandScalar c j (wave t 1 • h) X = wave t 40 * bandScalar c j h X := by
  have hPow (n : ℕ) : wave t n = (wave t 1)^n := by
    induction n with
    | zero => simp [wave]
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, ← ih]
      unfold wave
      rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h40 : wave t 40 = wave t 1 ^ 40 := by simpa using hPow 40
  unfold bandScalar
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hP : highSupport c j p
  · simp only [bandProduct, hP, ite_true, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, h40]
    ac_rfl
  · simp [bandProduct, hP]

set_option maxHeartbeats 800000 in
theorem BandReader.insertPacket_phase (hT : BandReader x S j T) (E : Envelopes)
    (t : ℝ) (v : x.H.E) :
    let U := numberPhase (S.fock c.hbar) t
    U (insertPacket T E j v) = wave t 40 • insertPacket T E j (U v) := by
  let U := numberPhase (S.fock c.hbar) t
  have hU {g : Amp} (hg : Amplitude g) : U (S.expVec g) = S.expVec (wave t 1 • g) :=
    numberPhase_expVec (S.fock c.hbar) t hg
  apply U.symm.injective
  rw [U.symm_apply_apply]
  apply eqByTotal S.total
  rintro ⟨f,hf⟩
  change ⟪S.expVec f, T.adjoint (packetMap x E j v)⟫_ℂ =
    ⟪S.expVec f, U.symm (wave t 40 • T.adjoint (packetMap x E j (U v)))⟫_ℂ
  obtain ⟨h,g,hh,hg,hhV,hgV,rfl⟩ := split_coherent_labels (lowRegion_measurable x) hf
  have hHigh : ∀ᵐ k ∂volume, k ∈ lowRegion x → (wave t 1 • h) k = 0 := by
    filter_upwards [hhV] with k hk
    exact fun h => by rw [Pi.smul_apply, hk h, smul_zero]
  have hLow : ∀ᵐ k ∂volume, k ∉ lowRegion x → (wave t 1 • g) k = 0 := by
    filter_upwards [hgV] with k hk
    exact fun h => by rw [Pi.smul_apply, hk h, smul_zero]
  rw [← U.inner_map_map _ (U.symm _), U.apply_symm_apply, hU hf, smul_add,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hT.coherent h g hh hg hhV hgV, hT.coherent _ _
    (amplitude_smul _ hh) (amplitude_smul _ hg) hHigh hLow, packetMap_ae E j v,
    packetMap_ae E j (U v)] with X hA hB hv hu
  rw [hA, hB, hv, hu, bandScalar_phase, ← hU hg, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, U.inner_map_map, map_mul]
  have h1 : conj (wave t 40) * wave t 40 = 1 := by
    rw [Complex.conj_mul', waveNorm, Complex.ofReal_one, one_pow]
  conv_lhs => rw [← one_mul (conj _ * _), ← h1]
  ac_rfl

theorem BandReader.insertPacket_graph (hT : BandReader x S j T) (E : Envelopes)
    {v z : x.H.E} (hv : Graph ((S.fock c.hbar).number.power 1) v z) :
    (S.fock c.hbar).number.graphBound 1 (insertPacket T E j v) (80 * ‖z‖) := by
  let B := insertPacket T E j
  let a := Complex.I * ((40 : ℝ) : ℂ)
  let D (i : ℕ) := if i = 0 then B else a • B
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one (fun u => by
    simpa only [one_mul] using hT.insertPacket_norm E u)
  have hNorm (i : ℕ) (_ : i ≤ 1) : ‖D i‖ ≤ 40 := by
    unfold D
    split
    · exact hB.trans (by norm_num)
    · rw [norm_smul, show ‖a‖ = 40 by simp [a]]
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 40)).trans_eq (mul_one _)
  have hDeriv (i : ℕ) (hi : i < 1) :
      HasDerivAt (fun t => conjugate (numberPhase (S.fock c.hbar) t) (D i)) (D (i+1)) 0 := by
    have : i = 0 := by omega
    subst i
    have hw : HasDerivAt (fun t => wave t 40) a 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const 40).ofReal_comp).const_mul Complex.I).cexp
      simpa [a, wave, Complex.real_smul, smul_eq_mul, mul_comm] using h
    apply (hw.smul_const B).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ContinuousLinearMap.ext fun u => ?_
    let U := numberPhase (S.fock c.hbar) t
    change U (insertPacket T E j (U.symm u)) = wave t 40 • insertPacket T E j u
    rw [hT.insertPacket_phase E t (U.symm u), U.apply_symm_apply]
  have h := physical_number_graph_of_orbit_derivatives (S.fock c.hbar) 1 hNorm hDeriv
    (v := v) (z := z) (by simpa only [Nat.cast_one] using hv)
  norm_num [D, B] at h
  exact h

theorem BandReader.scaled_insertPacket_graph (hT : BandReader x S j T) (E : Envelopes)
    {v z : x.H.E} (hv : Graph ((S.fock c.hbar).number.power 1) v z) :
    (S.fock c.hbar).number.graphBound 1 (insertPacket T E j (S.scaling (physicalS j) v))
      (80 * ‖z‖) := by
  let N := (S.fock c.hbar).number
  have hU : Transported N N (S.scaling (physicalS j)) :=
    fun _ hI u => (QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar)
      (show 0 < physicalS j by unfold physicalS; positivity) hI u).symm
  simpa only [LinearIsometryEquiv.norm_map] using
    hT.insertPacket_graph E ((transportPower hU 1 v z).mp hv)

end QG.Scalar.Measurements.Laboratory
