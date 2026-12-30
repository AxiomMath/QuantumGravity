import QG.Scalar.Fields.Transfers.NewtonMovingPhase
import QG.Scalar.Fields.Returns.Sharp.SharpReturnOscillation

/-! The instantaneous drift of a comoving column under the backward spectral wave. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral Fields
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private waveGroup_continuous waveGroup_derivative from QG.Scalar.Fields.Returns.Sharp.SharpReturnOscillation

set_option autoImplicit false

/-- The backward wave at a constant rate. -/
def newtonBackward {H : Hilbert} (E : Spectrum H) (r s : ℝ) : Unitary H H :=
  unitaryPhase E (waveBB (r * s)) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

theorem newton_backward_continuous {H : Hilbert} (E : Spectrum H) (r : ℝ) (v : H.E) :
    Continuous (fun s => newtonBackward E r s v) :=
  (waveGroup_continuous E v).comp (continuous_const.mul continuous_id)

/-- At a single date the ordinary Stone graph and the fitted energy graph
give the derivative of the backward-transported, displaced column.
The instantaneous scalar and Weyl phases centre the resulting residual. -/
theorem newton_instant_drift {H : Hilbert} (c : Constants) (S : Sectors H)
    (T : Unitary H H) (E : Spectrum H) {L : ℝ} (hL : 0 < L)
    {s d : ℝ} {f : ℝ → Amp} {g : Amp}
    (hf : ∀ b, Amplitude (f b))
    (hfw : ∀ b, Amplitude (weightAmp (labelWeight 1) (f b)))
    (hg : Amplitude g) (hgw : Amplitude (weightAmp (labelWeight 1) g))
    (hdf : HasDerivAt (fun b => ampLp (f b)) (ampLp g) s)
    (hdw : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
      (ampLp (weightAmp (labelWeight 1) g)) s)
    {v z a y K : H.E} (hz : Graph ((S.fock c.hbar).energy.power 1) v z)
    {G : Spectrum H} (hG : Stone G (fun b => S.displacement (b • g)))
    (hy : Graph G.operator v y)
    (ha : Graph E.operator (T (S.displacement (f s) v)) (T (S.displacement (f s) a))) :
    let U (b : ℝ) := ((S.displacement (f b)).trans T).trans (newtonBackward E (L / c.hbar) b)
    let χ := -(L ^ 2 * d / c.hbar) - (pairAmp (f s) g).im
    let w := (-(Complex.I * ((c.hbar⁻¹ : ℝ) : ℂ))) • K + (Complex.I * (χ : ℂ)) • v
    ∃ b, HasDerivAt (fun r => U r v) b s ∧
      ‖b + U s w‖ ≤ c.hbar⁻¹ * ‖L • (a - (L * d) • v) + c.hbar • y - K‖ := by
  intro U χ w
  let r := L / c.hbar
  let J := Complex.I • (y + (pairAmp (f s) g).im • v)
  have hDisplacement : HasDerivAt (fun q => S.displacement (f q) v)
      (S.displacement (f s) J) s := by
    simpa only [zero_add] using
      marked_moving_displacement_derivative S c.quantum hf hfw hg hgw hdf hdw
        (hasDerivAt_const s v) hz hG hy
  have hPlaced : HasDerivAt (fun q => T (S.displacement (f q) v))
      (T (S.displacement (f s) J)) s :=
    ((unitaryOp T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hDisplacement
  have hLine : HasDerivAt (fun q : ℝ => r * q) r s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul r
  have hWave : HasDerivAt (fun q => newtonBackward E r q (T (S.displacement (f s) v)))
      ((Complex.I * (r : ℂ)) • U s a) s := by
    have h := (waveGroup_derivative E ha (r * s)).scomp s hLine
    change HasDerivAt (fun q => newtonBackward E r q (T (S.displacement (f s) v)))
      (r • (Complex.I • U s a)) s at h
    simpa only [← Complex.coe_smul, smul_smul, mul_comm (r : ℂ) Complex.I] using h
  have hMoving := response_moving_clock_deriv (newtonBackward E r)
    (fun u => (newton_backward_continuous E r u).continuousAt) hPlaced hWave
  change HasDerivAt (fun q => U q v) ((Complex.I * (r : ℂ)) • U s a + U s J) s at hMoving
  rw [add_comm, ← map_smul, ← map_add] at hMoving
  refine ⟨_, hMoving, ?_⟩
  rw [← map_add, (U s).norm_map]
  let k := Complex.I * ((c.hbar⁻¹ : ℝ) : ℂ)
  let R := L • (a - (L * d) • v) + c.hbar • y
  have hk : ‖k‖ = c.hbar⁻¹ := by
    simp only [k, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le)]
  apply le_of_eq
  calc
    ‖J + (Complex.I * (r : ℂ)) • a + w‖ =
        ‖(-k) • K + J + (Complex.I * (χ : ℂ)) • v + (Complex.I * (r : ℂ)) • a‖ := by
      dsimp only [w, k]
      congr 1
      abel
    _ = ‖(-k) • K + k • R‖ :=
      newton_moving_cancellation H c hL d (pairAmp (f s) g).im v ((-k) • K) y a
    _ = c.hbar⁻¹ * ‖R - K‖ := by
      rw [show (-k) • K + k • R = k • (R - K) by
        rw [neg_smul, smul_sub, sub_eq_add_neg, add_comm], norm_smul, hk]

end QG.Scalar.Laboratory
