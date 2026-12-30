import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalWeights
import QG.Scalar.Laboratory.Communication.WorkingSpace.ComovingShift
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders

/-! Physical Weyl prices uniform over all incident labels of a given
reference weight. Each half shift has degree two per graph order
and the centered Wick flow has degree three. -/

noncomputable section
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Fields PlanePrice
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {H : Hilbert} {c : Constants}

private theorem half_displacement_price (S : Sectors H) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ {f : Amp}, Amplitude f →
      WeightedLabel f → normAmp (weightAmp (labelWeight (2*m+3)) f) ≤ M →
      RowPrice (S.jointEnergy h 1) m m ((D * M^2)^m)
        (unitaryOp (S.displacement ((1/2 : ℂ) • dilate L f))) := by
  obtain ⟨C,hC,h⟩ := jointWeyl_power_polynomial S hh m
  refine ⟨C * 2^2, by positivity, ?_⟩
  rintro L M hL hM f hf hw hN v b ⟨z,hz,hb⟩
  let g := (1/2 : ℂ) • f
  have hg : Amplitude g := amplitude_smul _ hf
  have hgW : WeightedLabel g := hw.smul _
  have hgD := dilate_valid (zero_lt_one.trans_le hL) hg
  obtain ⟨hJ, hJ'⟩ := dilated_joint_weight hL hg hgW (by omega : m+2 ≤ 2*m+3)
  have hhalf (n : ℕ) : weightAmp (labelWeight n) g = (1/2 : ℂ) • weightAmp (labelWeight n) f :=
    funext fun k => smul_comm (labelWeight n k : ℂ) (1/2 : ℂ) (f k)
  have hM₀ := zero_le_one.trans hM
  have hG : normAmp (weightAmp (labelWeight (2*m+3)) g) ≤ M := by
    rw [hhalf, ← ampLp_norm (amplitude_smul _ (hw _)), ampLp_smul _ (hw _), norm_smul,
      ampLp_norm (hw _), show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
    exact (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 1/2)).trans (by linarith)
  have hF : 1 + normAmp (weightAmp (jointLabelWeight (m+2)) (dilate L g)) ≤ 2*M := by
    rw [two_mul]
    exact add_le_add hM (hJ'.trans hG)
  have hA := h hgD (hgW.dilation hg hL 2) hJ hz
  rw [show dilate L g = (1/2 : ℂ) • dilate L f from dilate_smul_amp L _ _] at hA hF
  refine bound_enlarge hA (mul_le_mul ?_ hb (norm_nonneg _) (by positivity))
  rw [mul_assoc C (2^2), ← mul_pow]
  have hZ : 0 ≤ normAmp (weightAmp (jointLabelWeight (m+2)) ((1/2 : ℂ) • dilate L f)) :=
    Real.sqrt_nonneg _
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF 2) hC.le) _

private theorem quadratic_flow_price (A : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ {f : Amp}, Amplitude f →
      WeightedLabel f → normAmp (weightAmp (labelWeight (2*m+3)) f) ≤ M →
      let E := S.jointEnergy c.hbar 1
      let Q := (A.form (shift (dilate L f))).quadraticPart
      let R := (1 + Real.log L)^(2*m+7)*M
      ∀ ⦃v : H.E⦄ ⦃b : ℝ⦄, E.graphBound m v b →
        E.graphBound m (Q.action S B (-1/c.hbar) v) ((D*R^3)^m * b) := by
  obtain ⟨C, hC, h⟩ := physical_quadratic_control A S B
  let t := -1 / c.hbar
  let U := ∑ i ∈ Finset.range (m+1), 3 * C i
  let Y := 3 * (1+U) * |t| + 5
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hC i).le
  have hY : 0 < Y := by unfold Y; positivity
  refine ⟨4 * Y^3 * Real.exp 2, by positivity, ?_⟩
  rintro L M hL hM f hf hw hN E Q R v b ⟨z,hz,hb⟩
  let K i := 3 * quadraticLoad C L f i
  have hR : 1 ≤ R :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hL))) hM
  have hR₀ := zero_le_one.trans hR
  have hK (i) : 0 ≤ K i := by
    unfold K quadraticLoad normAmp
    positivity [hC i]
  have hSum : (∑ i ∈ Finset.range (m+1), K i) ≤ U * R := by
    unfold U
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [mul_assoc, show C i * R = C i * (1 + Real.log L)^(2*m+7)*M from (mul_assoc _ _ _).symm]
    exact mul_le_mul_of_nonneg_left (quadraticLoad_bound hC hL hf hw hi' hN) (by norm_num)
  let y := 3 * (1 + ∑ i ∈ Finset.range (m+1), K i) * |t| + 5
  have hy : 0 ≤ y := by
    have hs := Finset.sum_nonneg (s := Finset.range (m+1)) (fun i _ => hK i)
    unfold y
    positivity
  have hy' : y ≤ Y*R := by
    rw [show Y*R = 3 * (R+U*R)*|t| + 5*R by unfold Y; ring]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hR hSum) (by norm_num)) (abs_nonneg _))
      (le_mul_of_one_le_right (by norm_num) hR)
  refine bound_enlarge (jointQuadratic_price A S B (h hL hf hw) m t hz)
    (mul_le_mul ?_ hb (norm_nonneg _) (by positivity))
  change (4 * y^3 * Real.exp 2)^m ≤ _
  rw [show 4 * Y^3 * Real.exp 2 * R^3 = 4 * (Y * R)^3 * Real.exp 2 by ring]
  gcongr

/-- The degree is independent of the scale and the underlying plane. -/
theorem physical_weyl_price (A : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ {f : Amp}, Amplitude f →
      WeightedLabel f → normAmp (weightAmp (labelWeight (2*m+3)) f) ≤ M →
      let R := (1 + Real.log L)^(2*m+7)*M
      RowPrice (S.jointEnergy c.hbar 1) m m ((C * R^7)^m)
        (unitaryOp (A.W S B (dilate L f))) := by
  obtain ⟨D,hD,hH⟩ := half_displacement_price S c.quantum m
  obtain ⟨K,hK,hQ⟩ := quadratic_flow_price A S B m
  refine ⟨max 1 (D^2*K), le_max_left _ _, ?_⟩
  intro L M hL hM f hf hw hN R v b hv
  have hMR : M ≤ R := le_mul_of_one_le_left (zero_le_one.trans hM)
    (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hL)))
  have hR := hM.trans hMR
  have hH' := hH hL hR hf hw (hN.trans hMR)
  let P := A.form (shift (dilate L f))
  let t := -1 / c.hbar
  have h₁ := hQ hL hM hf hw hN (hH' hv)
  have h₂ := bound_smul (wave t (P.r/4)) h₁
  rw [waveNorm, one_mul] at h₂
  change (S.jointEnergy c.hbar 1).graphBound m (A.W S B (dilate L f) v) _
  rw [physical_weyl_half_shift A S B (dilate_valid (zero_lt_one.trans_le hL) hf)]
  refine bound_enlarge (hH' h₂) ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
    show D * R^2 * (K * R^3) * (D * R^2) = D^2*K*R^7 by ring]
  have hb := bound_nonneg hv
  have hR₀ := zero_le_one.trans hR
  gcongr
  exact le_max_right _ _

end QG.Scalar.Measurements.Laboratory
