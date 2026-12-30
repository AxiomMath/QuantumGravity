import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Laboratory.Paths.PathCutEnergy

/-! The natural physical graph order for a commuting Newton launch. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields QG.Spectral
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private newtonOpening_scaling_power from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 900000 in
/-- A scaled ordinary displacement has the order-`m` graph price on the
free Fock space. -/
theorem newton_bare_scaled_power {H : Hilbert} (c : Constants) (S : Sectors H)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ v y,
      Graph ((S.jointEnergy c.hbar 1).power m) v y →
        (S.fock c.hbar).energy.graphBound m (S.scaling L (S.displacement (L • amplitude c.hbar z) v))
          (C * L^m * ‖y‖) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨D, hD, hDisplace⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum m
  let N := normAmp (weightAmp (labelWeight (m + 2)) (amplitude c.hbar z))
  let K := (D * (1 + N)^2)^m
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨(2 : ℝ)^m * (1 + K), by positivity, ?_⟩
  intro L hL v y hy
  have hLpos := zero_lt_one.trans_le hL
  let g := amplitude c.hbar (L • z)
  have hg : Amplitude g := amplitude_valid c.quantum _
  have hw : Amplitude (weightAmp (labelWeight (m + 2)) g) :=
    weighted_amplitude_valid (m + 2) c.quantum _
  have hNorm : normAmp (weightAmp (labelWeight (m + 2)) g) = L * N := by
    rw [show g = L • amplitude c.hbar z from amplitude_smul_label _ _ _,
      weightAmp_real_smul, normAmp_real_smul _ (weighted_amplitude_valid (m + 2) c.quantum z),
      abs_of_pos hLpos]
  have hLabel : 1 + normAmp (weightAmp (labelWeight (m + 2)) g) ≤ L * (1 + N) := by
    rw [hNorm, mul_add, mul_one]
    exact add_le_add hL le_rfl
  obtain ⟨d, hd, hdN⟩ := hDisplace hg hw hy
  have hCost : ‖d‖ ≤ K * L^(2*m) * ‖y‖ := hdN.trans (by
    calc
      _ ≤ (D * (L * (1 + N))^2)^m * ‖y‖ := by
        have hLabel₀ : 0 ≤ 1 + normAmp (weightAmp (labelWeight (m + 2)) g) :=
          add_nonneg zero_le_one (Real.sqrt_nonneg _)
        gcongr
      _ = _ := by
        rw [show D * (L * (1 + N))^2 = L^2 * (D * (1 + N)^2) by ring,
          mul_pow, ← pow_mul]
        dsimp only [K]
        ring)
  obtain ⟨e, he, heN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum hm hd).2
  obtain ⟨s, hs, hsN⟩ := newtonOpening_scaling_power c S hLpos m he
  rw [← amplitude_smul_label]
  refine ⟨s, hs, ?_⟩
  have hV : ‖S.displacement g v‖ ≤ ‖y‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact powerExpansive (S.joint_nonnegative c.quantum zero_le_one) hm hy
  have hInv : L⁻¹ ^ m * L^(2*m) = L^m := by
    rw [two_mul, pow_add, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hLpos.ne', one_pow, one_mul]
  have hScale : L⁻¹ ^ m * ‖e‖ ≤ K * L^m * ‖y‖ := by
    calc
      _ ≤ L⁻¹ ^ m * (K * L^(2*m) * ‖y‖) :=
        mul_le_mul_of_nonneg_left (heN.trans hCost) (by positivity)
      _ = _ := by
        rw [show L⁻¹ ^ m * (K * L^(2*m) * ‖y‖) = K * (L⁻¹ ^ m * L^(2*m)) * ‖y‖ by ring,
          hInv]
  have hV' : ‖S.displacement g v‖ ≤ L^m * ‖y‖ :=
    hV.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hL))
  calc
    ‖s‖ ≤ (2 : ℝ)^m * (L^m * ‖y‖ + K * L^m * ‖y‖) :=
      hsN.trans (mul_le_mul_of_nonneg_left (add_le_add hV' hScale) (by positivity))
    _ = _ := by ring

/-- A commuting first kick on the placed scaled input equals placement
after the ordinary displacement and dilation. -/
theorem newton_momentum_power_entry (w : Field x) (S : Sectors x.H) (A : Shear c)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hComm : commutingShift z = 0) {L : ℝ} (hL : 0 < L) (v : x.H.E) :
    w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L v)) =
      x.J (S.scaling L (S.displacement (L • amplitude c.hbar z) v)) := by
  have hg : Amplitude (L • amplitude c.hbar z) := by
    rw [← amplitude_smul_label]
    exact amplitude_valid c.quantum _
  have hKick := sharpReturn_firstKick_eq_ordinary A S B hx w z hComm hL 1 (S.scaling L v)
  rw [mul_one] at hKick
  rw [hKick, S.scaling_displacement hL hg]
  rw [show dilate L (L • amplitude c.hbar z) = L • dilate L (amplitude c.hbar z) from
    dilate_smul_amp L (L : ℂ) _]

/-- The physical order-`m` graph of a commuting launch costs at most
`C * L^m` times the incident order-`m` joint graph norm. -/
theorem newton_momentum_power_forward (w : Field x) (S : Sectors x.H) (A : Shear c)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hComm : commutingShift z = 0) (m : ℕ) (ho : PathForward x m) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (v y : x.H.E),
      Graph ((S.jointEnergy c.hbar 1).power m) v y →
        x.D.energy.graphBound m (w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L v)))
          (C * L^m * ‖y‖) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨C, hC, hBare⟩ := newton_bare_scaled_power c S z m
  obtain ⟨M, hM, hForward⟩ := ho
  refine ⟨M * C, mul_nonneg hM hC, ?_⟩
  intro L hL v y hy
  obtain ⟨s, hs, hsN⟩ := hBare hL v y hy
  rw [← hF] at hs
  obtain ⟨q, hq, hqN⟩ := hForward _ _ hs
  rw [newton_momentum_power_entry w S A B hx z hComm (zero_lt_one.trans_le hL) v]
  refine ⟨q, hq, hqN.trans ?_⟩
  calc
    M * ‖s‖ ≤ M * (C * L^m * ‖y‖) := mul_le_mul_of_nonneg_left hsN hM
    _ = _ := by ring

theorem newton_momentum_power (w : Field x) (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ho : QG.Scalar.Integration.RegisteredCutOrders x)
    (z : Label) (hComm : commutingShift z = 0) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (v y : x.H.E),
      Graph ((S.jointEnergy c.hbar 1).power m) v y →
        x.D.energy.graphBound m (w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L v)))
          (C * L^m * ‖y‖) :=
  newton_momentum_power_forward w S A B hx z hComm m (ho.forward m (Nat.cast_nonneg m))

end QG.Scalar.Laboratory
