import QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleGaussian
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

/-! Uniform finite-order graph control of the ordinary linear Stone column. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition Removal QG.Spectral QG.Scalar.Fields

open private response_weight_le_of_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

variable {H : Hilbert} {c : Constants}

private theorem selectedReceiver_linearLabel {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hW : Amplitude (weightAmp (labelWeight (m+1)) f)) :
    Amplitude (weightAmp (labelWeight m)
      (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f)) ∧
    normAmp (weightAmp (labelWeight m) (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f)) ≤
      c.hbar * normAmp (weightAmp (labelWeight (m+1)) f) := by
  let p (k : Space3) := labelWeight m k * ‖k‖
  have hp : Measurable p := (LabelBounds.measurable_labelWeight m).mul measurable_norm
  have hpq (k : Space3) : |p k| ≤ |labelWeight (m+1) k| := by
    have hp₀ : 0 ≤ p k := by dsimp [p, labelWeight]; positivity
    rw [abs_of_nonneg hp₀, abs_of_nonneg (by dsimp [labelWeight]; positivity)]
    have hh := mul_le_mul_of_nonneg_left (show ‖k‖ ≤ 1 + ‖k‖ by linarith)
      (show 0 ≤ labelWeight m k by dsimp [labelWeight]; positivity)
    exact hh.trans_eq (by simp only [labelWeight, pow_succ]; ring)
  obtain ⟨hpW, hpN⟩ := response_weight_le_of_weight hf hp hW hpq
  have hEq : weightAmp (labelWeight m) (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f) =
      (Complex.I * (c.hbar : ℂ)) • weightAmp p f := by
    funext k i
    simp only [p, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hEq]
  refine ⟨amplitude_smul _ hpW, ?_⟩
  rw [← ampLp_norm (amplitude_smul _ hpW), ampLp_smul _ hpW, norm_smul,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg c.quantum.le,
    ampLp_norm hpW]
  exact mul_le_mul_of_nonneg_left hpN c.quantum.le

private theorem selectedReceiver_freeLabel {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (labelWeight 1) f)) :
    Amplitude (weightAmp (fun k => c.hbar * ‖k‖) f) := by
  have hp (k : Space3) : |‖k‖| ≤ |labelWeight 1 k| := by
    rw [abs_of_nonneg (norm_nonneg k), abs_of_nonneg (by unfold labelWeight; positivity)]
    unfold labelWeight
    rw [pow_one]
    exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
  have ha := (response_weight_le_of_weight hf measurable_norm hW hp).1
  have hEq : weightAmp (fun k => c.hbar * ‖k‖) f =
      (c.hbar : ℂ) • weightAmp (fun k => ‖k‖) f := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  exact hEq ▸ amplitude_smul _ ha

/-- One constant, chosen before the label, controls the first `n` graph
steps of the exact ordinary Stone generator by its center's weighted norm. -/
theorem selectedReceiver_stoneBudget (S : Sectors H) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      let u := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f
      let A := (S.fock c.hbar).energy
      ∃ (X : Spectrum H) (T : Module.End ℂ (movingEnergyCore A)),
        Stone X (fun t => S.displacement (t • u)) ∧
        (∀ v, Graph X.operator v.1 (T v).1) ∧
        ∀ m < n, movingCoreBound T m (m+1) (C * normAmp (weightAmp (labelWeight (n+1)) f)) := by
  choose C hC hReal using fun m => ordinary_linear_energy_graph S c.quantum m
  let K := ∑ m ∈ Finset.range n, C m
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ => (hC m).le
  refine ⟨K * c.hbar, mul_nonneg hK c.quantum.le, ?_⟩
  intro f hf hW u A
  have hu : Amplitude u := amplitude_smul _ (selectedReceiver_freeLabel hf (hW 1))
  have huW (m : ℕ) : Amplitude (weightAmp (labelWeight (m+1)) u) :=
    (selectedReceiver_linearLabel hf (m+1) (hW (m+2))).1
  obtain ⟨X, T, _, hX, hT, _, _⟩ := movingCore_ordinaryStone S c.quantum hu huW
  refine ⟨X, T, hX, hT, ?_⟩
  intro m hm v
  obtain ⟨P,Y,_,_,hY,_,hP,hComm,_⟩ := hReal m hu (huW m) hX
  let z := movingCorePower A (m+1) v
  have hA := (S.energyScale c.quantum).nonnegative
  have hv : v.1 = graphInverse A 1 (graphInverse A m z) := by
    rw [← graphInverse_add hA, Nat.add_comm 1 m]
    exact (graphInverse_iff hA (m+1) _ _).mp (movingCorePower_graph A (m+1) v)
  have hv' : (T v).1 = P (graphInverse A m z) :=
    graphUnique (hT v) (hv ▸ hP (graphInverse A m z))
  have hGraph : Graph (A.power m) (T v).1 (Y z) := by
    rw [hv']
    exact (graphInverse_iff hA m _ _).mpr (hComm z)
  rw [graphUnique (movingCorePower_graph A m (T v)) hGraph]
  have hLabel := (selectedReceiver_linearLabel (c := c) hf (m+1) (hW (m+2))).2
  have hMono : normAmp (weightAmp (labelWeight (m+2)) f) ≤
      normAmp (weightAmp (labelWeight (n+1)) f) := by
    apply (response_weight_le_of_weight hf (LabelBounds.measurable_labelWeight (m+2))
      (hW (n+1)) ?_).2
    intro k
    have h₁ : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [abs_of_nonneg (by unfold labelWeight; positivity),
      abs_of_nonneg (by unfold labelWeight; positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (show m+2 ≤ n+1 by omega))
      (by positivity)
  have hCk : C m ≤ K := Finset.single_le_sum (f := C) (fun i _ => (hC i).le)
    (Finset.mem_range.mpr hm)
  have hYN : ‖Y‖ ≤ (K * c.hbar) * normAmp (weightAmp (labelWeight (n+1)) f) := by
    calc
      _ ≤ C m * normAmp (weightAmp (labelWeight (m+1)) u) := hY
      _ ≤ C m * (c.hbar * normAmp (weightAmp (labelWeight (m+2)) f)) :=
        mul_le_mul_of_nonneg_left hLabel (hC m).le
      _ ≤ K * (c.hbar * normAmp (weightAmp (labelWeight (n+1)) f)) :=
        mul_le_mul hCk (mul_le_mul_of_nonneg_left hMono c.quantum.le)
          (mul_nonneg c.quantum.le (Real.sqrt_nonneg _)) hK
      _ = _ := by ring
  exact (Y.le_opNorm z).trans (mul_le_mul_of_nonneg_right hYN (norm_nonneg z))

end QG.Scalar.Integration
