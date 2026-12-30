import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightClock
import QG.Scalar.BlackHoles.Records.Outgoing.ClockScheduleDerivative

/-! The physical clock derivative on piecewise smooth full-clock columns. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

open private clockTick_on_mode from QG.Scalar.BlackHoles.Records.Outgoing.ClockWork

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

private theorem fourierAdjoint_mode_inner (Y : Engine E)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (j : Fin (dimension R Y.dial.T)) (u : E.kit.H.E)
    (φ : (ClockL2 E.kit.H).E) {f : ℝ → E.kit.H.E}
    (hf : (φ : ℝ → E.kit.H.E) =ᵐ[volume.restrict (Ioc 0 Y.dial.T)] f) :
    ⟪Y.parts.pair u (ket j), U.toContinuousLinearMap.adjoint φ⟫_ℂ =
      (Real.sqrt Y.dial.T : ℂ)⁻¹ *
        ∫ q in (0 : ℝ)..Y.dial.T, cis (-modePrice Y.dial.T j.val * q) * ⟪u,f q⟫_ℂ := by
  let T := Y.dial.T
  let freq := modePrice T j.val
  let s : ℂ := (Real.sqrt T : ℂ)⁻¹
  have hmode : (U (Y.parts.pair u (ket j)) : ℝ → E.kit.H.E) =ᵐ[volume]
      (Ioc 0 T).indicator (fun q => (s * cis (freq * q)) • u) := by
    filter_upwards [hU (ket j) u, dialFourierModeL2_ae Y.dial (T / 2) 0 j]
      with q hq hm
    rw [hq, dialFourierIso_ket, hm]
    unfold dialFourierMode
    rw [sub_self, add_halves]
    by_cases hq : q ∈ Ioc 0 T
    · simp only [indicator_of_mem hq, add_zero, s, freq, T]
    · simp only [indicator_of_notMem hq, zero_smul]
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪U (Y.parts.pair u (ket j)),φ⟫_ℂ = _
  rw [L2.inner_def]
  have he : (∫ q, ⟪U (Y.parts.pair u (ket j)) q,φ q⟫_ℂ) =
      ∫ q, (Ioc 0 T).indicator (fun q => s * (cis (-freq * q) * ⟪u,f q⟫_ℂ)) q := by
    apply integral_congr_ae
    have hf' := (ae_restrict_iff' measurableSet_Ioc).mp hf
    filter_upwards [hmode, hf'] with q hm hq
    rw [hm]
    by_cases hmem : q ∈ Ioc 0 T
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, hq hmem, inner_smul_left,
        map_mul, map_inv₀, Complex.conj_ofReal]
      have hcis : conj (cis (freq * q)) = cis (-freq * q) := by
        unfold cis
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1
        push_cast
        ring
      rw [hcis, mul_assoc]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, inner_zero_left]
  rw [he, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Y.dial.pos.le,
    intervalIntegral.integral_const_mul]

private theorem negative_mode_at_period (T : ℝ) (hT : 0 < T) (j : ℕ) :
    cis (-modePrice T j * T) = 1 := by
  have he : -modePrice T j * T = -((j : ℝ) * (2 * Real.pi)) := by
    unfold modePrice
    field_simp [hT.ne']
  change Complex.exp (Complex.I * ((-modePrice T j * T : ℝ) : ℂ)) = 1
  rw [he]
  have hz : Complex.I * ((-((j : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) =
      (((-(j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hz, Complex.exp_int_mul_two_pi_mul_I]

/-- The derivative in the installed period projects to the literal tick.
The clock column may have different smooth formulas on different calendar
pieces. Matching period traces, including two zero endpoint traces, remove
the only boundary contribution. -/
theorem autonomous_projected_tick_of_periodic_pieces (Y : Engine E)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (φ p : (ClockL2 E.kit.H).E) (f f' : ℝ → E.kit.H.E)
    (hφ : (φ : ℝ → E.kit.H.E) =ᵐ[volume.restrict (Ioc 0 Y.dial.T)] f)
    (hp : (p : ℝ → E.kit.H.E) =ᵐ[volume.restrict (Ioc 0 Y.dial.T)]
      fun q => (-Complex.I) • f' q)
    (days : ℕ → ℝ) (N : ℕ) (h₀ : days 0 = 0) (hT : days N = Y.dial.T)
    (hcont : Continuous f) (hperiod : f Y.dial.T = f 0)
    (hd : ∀ k < N, ∀ q ∈ Ioo (min (days k) (days (k + 1))) (max (days k) (days (k + 1))),
      HasDerivAt f (f' q) q)
    (hi : ∀ k < N, IntervalIntegrable f' volume (days k) (days (k + 1))) :
    U.toContinuousLinearMap.adjoint p =
      clockTick Y (U.toContinuousLinearMap.adjoint φ) := by
  apply eqByTotal (clock_mode_total Y)
  rintro ⟨u, j⟩
  let T := Y.dial.T
  let freq := modePrice T j.val
  let g (q : ℝ) := ⟪u,f q⟫_ℂ
  let g' (q : ℝ) := ⟪u,f' q⟫_ℂ
  have hgc : Continuous g := (innerSL ℂ u).continuous.comp hcont
  have hgd (k : ℕ) (hk : k < N) (q : ℝ)
      (hq : q ∈ Ioo (min (days k) (days (k + 1))) (max (days k) (days (k + 1)))) :
      HasDerivAt g (g' q) q :=
    ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q (hd k hk q hq)
  have hgi (k : ℕ) (hk : k < N) : IntervalIntegrable g' volume (days k) (days (k + 1)) :=
    intervalIntegrable_iff.mpr ((innerSL ℂ u).integrable_comp (hi k hk).def')
  have hphase : Continuous (fun q : ℝ => cis (-freq * q)) := by unfold cis; fun_prop
  have hweighted (k : ℕ) (hk : k < N) :
      IntervalIntegrable (fun q => cis (-freq * q) • g' q) volume (days k) (days (k + 1)) :=
    (hgi k hk).continuousOn_smul hphase.continuousOn
  have hint := clock_phase_partition_derivative (H := .mk ℂ) g g' (-freq) days N
    hgc hgd hweighted hgi
  rw [h₀, hT] at hint
  change (∫ q in (0 : ℝ)..T, cis (-freq * q) * g' q) =
    cis (-freq * T) * g T - cis (-freq * 0) * g 0 -
      (Complex.I * ((-freq : ℝ) : ℂ)) * (∫ q in (0 : ℝ)..T, cis (-freq * q) * g q) at hint
  rw [negative_mode_at_period T Y.dial.pos, mul_zero, show cis 0 = 1 by simp [cis],
    one_mul, one_mul, show g T = g 0 by unfold g T; rw [hperiod], sub_self, zero_sub] at hint
  rw [fourierAdjoint_mode_inner Y U hU j u p hp, ← clockTick_symmetric,
    clockTick_on_mode, inner_smul_left, Complex.conj_ofReal,
    fourierAdjoint_mode_inner Y U hU j u φ hφ]
  change (Real.sqrt T : ℂ)⁻¹ * (∫ q in (0 : ℝ)..T, cis (-freq * q) * ⟪u,(-Complex.I) • f' q⟫_ℂ) =
    (freq : ℂ) * ((Real.sqrt T : ℂ)⁻¹ * ∫ q in (0 : ℝ)..T, cis (-freq * q) * g q)
  simp_rw [inner_smul_right, show ∀ q : ℝ, ⟪u,f' q⟫_ℂ = g' q from fun _ => rfl,
    mul_left_comm (cis _)]
  rw [intervalIntegral.integral_const_mul, hint, Complex.ofReal_neg]
  generalize (∫ q in (0 : ℝ)..T, cis (-freq * q) * g q) = z
  calc
    _ = (Real.sqrt T : ℂ)⁻¹ * (-(Complex.I * Complex.I) * (freq : ℂ) * z) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

end QG.Scalar.Records
