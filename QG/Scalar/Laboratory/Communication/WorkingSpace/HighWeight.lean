import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisWeight
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisPlane
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl

/-! Uniform weighted-label and Weyl graph prices on the actual packet axes. -/

noncomputable section
open MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Approximation Fields Canonical.InstalledSupply
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private singleAxis_shift from QG.Scalar.Laboratory.Communication.WorkingSpace.AxisPlane

variable {c : Constants} {x : Realized c}

/-- The packet support has radius at most a constant times the band date. -/
private theorem packet_radial_upper {j : ℕ} (hj : 1 ≤ (j : ℝ)) (i : Fin 40) {k : Space3}
    (hk : |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ)) :
    ‖k‖ ≤ (421 / c.length) * j := by
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hs₁ : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc : carrier j ≤ (j : ℝ) + 2 := by
    unfold carrier
    calc
      _ ≤ ((j : ℝ) + Real.sqrt 2)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  have hi : (i.val : ℝ) ≤ 40 := by exact_mod_cast i.isLt.le
  have hb : bandSlot j i ≤ 140 * ((j : ℝ) + 2) := by
    unfold bandSlot
    exact mul_le_mul (by linarith) hc (by unfold carrier; positivity) (by norm_num)
  have hw : (j : ℝ)^(-3 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hj (by norm_num)
  have hu := (le_abs_self _).trans (hk.le.trans hw)
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  nlinarith only [hu, hb, hj]

private theorem highLabel_norm {f : Amp} (hf : Amplitude f) (hN : normAmp f = 1)
    {n : ℕ} {a : ℂ} {B : ℝ} (hB : 0 ≤ B) (hW : Amplitude (weightAmp (labelWeight n) (a • f)))
    (hSupp : ∀ k ∈ tsupport f, labelWeight n k ≤ B) :
    normAmp (weightAmp (labelWeight n) (a • f)) ≤ ‖a‖ * B := by
  let g := ((‖a‖ * B : ℝ) : ℂ) • f
  have hg : Amplitude g := amplitude_smul _ hf
  have hn : normAmp g = ‖a‖ * B := by
    rw [← ampLp_norm hg, ampLp_smul _ hf, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hB), ampLp_norm hf, hN, mul_one]
  rw [← hn]
  apply normAmp_le_of_component_le hW hg
  intro k i
  by_cases hk : k ∈ tsupport f
  · simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg a) hB), g]
    rw [abs_of_nonneg (show 0 ≤ labelWeight n k by unfold labelWeight; positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by rw [mul_comm (labelWeight n k)]; exact mul_le_mul_of_nonneg_left (hSupp k hk) (norm_nonneg _))
      (norm_nonneg _)
  · have hz := image_eq_zero_of_notMem_tsupport hk
    simp [weightAmp, g, hz]

private theorem highMode_norm {f : Amp} (hf : Amplitude f) (hN : normAmp f = 1)
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hq : WeightedLabel (modeQ f)) (hp : WeightedLabel (modeP f))
    (hSupp : ∀ k ∈ tsupport f, labelWeight n k ≤ B) :
    normAmp (weightAmp (labelWeight n) (modeQ f)) +
      normAmp (weightAmp (labelWeight n) (modeP f)) ≤ (2 / Real.sqrt 2) * B := by
  let a : ℂ := Complex.I / Real.sqrt 2
  let b : ℂ := -(Real.sqrt 2 : ℂ)⁻¹
  have ha : ‖a‖ = (Real.sqrt 2)⁻¹ := by
    simp [a, Complex.norm_real, Real.sqrt_nonneg, one_div]
  have hb : ‖b‖ = (Real.sqrt 2)⁻¹ := by
    simp [b, norm_inv, Complex.norm_real, Real.sqrt_nonneg]
  change normAmp (weightAmp (labelWeight n) (a • f)) +
    normAmp (weightAmp (labelWeight n) (b • f)) ≤ _
  calc
    _ ≤ ‖a‖ * B + ‖b‖ * B :=
      add_le_add (highLabel_norm hf hN hB (hq n) hSupp) (highLabel_norm hf hN hB (hp n) hSupp)
    _ = _ := by rw [ha, hb, div_eq_mul_inv]; ring

/-- The real and imaginary quadratures of one normalized packet have a
uniform polynomial weighted norm, independent of the envelope. -/
theorem highPacket_weight (c : Constants) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {x : Realized c} {j : ℕ}, 1 ≤ (j : ℝ) →
      ∀ (E : Envelopes) (i : Fin 40), let f := packetAmp c E j i
      Annular f → pairAmp f f = 1 →
      (∀ k ∈ tsupport f, lowEdge x ≤ c.length * ‖k‖ ∧
        |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ)) →
      (WeightedLabel (modeQ f) ∧ WeightedLabel (modeP f)) ∧
        normAmp (weightAmp (labelWeight n) (modeQ f)) +
        normAmp (weightAmp (labelWeight n) (modeP f)) ≤ A * (j : ℝ)^n := by
  let R := 1 + 421 / c.length
  let L := 1 + c.length⁻¹^(-3 / 4 : ℝ)
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨(2 / Real.sqrt 2) * (R^n * L), by positivity, ?_⟩
  intro x j hj E i f hf hN hSupp
  have hq := (WeightedLabel.annular hf).smul (Complex.I / Real.sqrt 2)
  have hp := (WeightedLabel.annular hf).smul (-(Real.sqrt 2 : ℂ)⁻¹)
  refine ⟨⟨hq, hp⟩, ?_⟩
  let B := R^n * L * (j : ℝ)^n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hNorm : normAmp f = 1 := by simp [normAmp, hN]
  have hBound (k : Space3) (hk : k ∈ tsupport f) : labelWeight n k ≤ B := by
    have hu := packet_radial_upper hj i (hSupp k hk).2
    have hInf : c.length⁻¹ ≤ ‖k‖ := by
      rw [← one_div, div_le_iff₀ hl]
      have hLow : (1 : ℝ) ≤ lowEdge x := le_max_left _ _
      rw [mul_comm]
      exact hLow.trans (hSupp k hk).1
    have hTail : 1 + ‖k‖ ^ (-3 / 4 : ℝ) ≤ L := by
      exact add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hl) hInf (by norm_num : (-3 / 4 : ℝ) ≤ 0))
    have hBase : 1 + ‖k‖ ≤ R * j := by dsimp [R]; rw [add_mul, one_mul]; linarith
    calc
      labelWeight n k ≤ (R * j)^n * L := by
        unfold labelWeight
        gcongr
      _ = B := by dsimp [B]; rw [mul_pow]; ring
  simpa only [B, mul_assoc] using highMode_norm hf.1 hNorm hB hq hp hBound

/-- All one-axis Weyl displacements have a common date-polynomial price
on the joint graph, with no dependence on the envelope or axis. -/
theorem highPacket_axis_prices (S : Sectors x.H) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {j : ℕ}, 1 ≤ (j : ℝ) →
      ∀ (E : Envelopes),
      (∀ i, let f := packetAmp c E j i
        Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
          lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ)) →
      Shift (modeQ ∘ packetAmp c E j) (modeP ∘ packetAmp c E j) →
      ∀ (i : Fin 40) (z : PhaseSpace 1), RowPrice (S.jointEnergy c.hbar 1) m m
        ((C * (j : ℝ)^((m + 2) * 2 * m)) * (1 + ‖z‖)^(2*m))
        (unitaryOp (S.displacement (planeAmp (fun _ : Fin 1 => modeQ (packetAmp c E j i))
          (fun _ : Fin 1 => modeP (packetAmp c E j i)) z))) := by
  obtain ⟨A, hA, hWeight⟩ := highPacket_weight c (m + 2)
  obtain ⟨K, hK, hW⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum m
  refine ⟨max 1 ((K * (1+A)^2)^m), le_max_left _ _, ?_⟩
  rintro j hj E hPacket hShift i z v b ⟨y, hy, hb⟩
  have hP := hPacket i
  obtain ⟨⟨hq, hp⟩, hN⟩ := hWeight (x := x) hj E i hP.1 hP.2.1 hP.2.2
  let f := planeAmp (fun _ : Fin 1 => modeQ (packetAmp c E j i))
    (fun _ : Fin 1 => modeP (packetAmp c E j i)) z
  have hf : Amplitude f := planeAmp_valid (singleAxis_shift hShift i) z
  obtain ⟨hw, hn⟩ := axisPlane_weightedAmp (labelWeight (m + 2)) (hq _) (hp _) z
  have hjp : 1 ≤ (j : ℝ)^(m+2) := one_le_pow₀ hj
  have hPrice : 1 + normAmp (weightAmp (labelWeight (m+2)) f) ≤
      (1 + A) * (j : ℝ)^(m+2) * (1 + ‖z‖) := by
    calc
      _ ≤ 1 + ‖z‖ * (A * (j : ℝ)^(m+2)) :=
        add_le_add le_rfl (hn.trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _)))
      _ ≤ (1 + A) * (j : ℝ)^(m+2) + ‖z‖ * ((1 + A) * (j : ℝ)^(m+2)) := by
        apply add_le_add
        · exact hjp.trans (le_mul_of_one_le_left (by positivity) (by linarith))
        · gcongr
          linarith
      _ = _ := by ring
  refine PlanePrice.bound_enlarge (hW hf hw hy) ?_
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans hb
  have hNorm : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) f) := Real.sqrt_nonneg _
  calc
    _ ≤ (K * ((1 + A) * (j : ℝ)^(m+2) * (1 + ‖z‖))^2)^m * b := by gcongr
    _ = (K * (1 + A)^2)^m * (j : ℝ)^((m+2)*2*m) * (1 + ‖z‖)^(2*m) * b := by
      simp only [mul_pow, pow_mul]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end QG.Scalar.Measurements.Laboratory
