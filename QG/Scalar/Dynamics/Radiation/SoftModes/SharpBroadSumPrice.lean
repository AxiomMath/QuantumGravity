import QG.Scalar.Dynamics.Radiation.SoftModes.BroadSumHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentBound
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadHalfDecay

/-! Summing the near and uncut tangent prices at a fixed scale. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
  {δ a : ℝ}

private theorem broad_amp_sum_price {d : ℝ} (hd : 0 ≤ d) (S : Finset ℕ)
    {v : ℕ → Amp} {P : ℕ → ℝ}
    (h : ∀ i ∈ S, Amplitude (v i) ∧ d*normAmp (v i) ≤ P i) :
    Amplitude (∑ i ∈ S, v i) ∧ d*normAmp (∑ i ∈ S, v i) ≤ ∑ i ∈ S, P i := by
  induction S using Finset.induction_on with
  | empty => simp [zero_amplitude]
  | insert i S hi ih =>
    obtain ⟨hv,hP⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨hV,hPS⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨amplitude_add hv hV, (mul_le_mul_of_nonneg_left (normAmp_add_bound hv hV) hd).trans ?_⟩
    rw [mul_add]
    exact add_le_add hP hPS

/-- The two-sided dyadic weight absorbs the retained shell sum for both
the tangent coefficient and the velocity of the fitted symbol. -/
theorem broad_tangent_sum_price {l ε : ℝ} {f g : Amp} {α : ℝ} {j : ℕ} {b : Bool}
    {hl : 1 ≤ l} {hf : Amplitude f} (hε : 0 ≤ ε) (hS : BroadSymbol C w δ a j b hl hf α g)
    {I : Finset ℕ} (hI : ∀ i, i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32)
    (h : ∀ i, l^(98/100:ℝ) ≤ idealColourCutRadius w i → idealColourCutRadius w i ≤ l^32 →
      let s := idealColourCutRadius w i
      let P := ε * Real.sqrt (min (l/s) (s/l))
      (s < l^(102/100:ℝ) → BroadTangentBound (broadNearHessian C w δ a j hl hf i) P ∧
        Amplitude (broadNearDirection C w δ a j hl hf i) ∧
        c.hbar/l * normAmp (broadNearDirection C w δ a j hl hf i) ≤ P) ∧
      (l^(102/100:ℝ) ≤ s → BroadTangentBound (fun v => broadKernelDirection C w i hl hf v.2) P ∧
        Amplitude (newtonCubicVelocity C w i hl hf) ∧
        c.hbar/l * normAmp (newtonCubicVelocity C w i hl hf) ≤ P)) :
    BroadTangentBound (broadSumHessian C w δ a j I hl hf) (16*ε) ∧
      c.hbar/l * normAmp g ≤ 16*ε := by
  classical
  obtain ⟨J,hJ,_,hg⟩ := hS
  have he : J = I := Finset.ext fun i => (hJ i).trans (hI i).symm
  subst J
  let M := (I.filter fun i => r (w.d+i) < l^(102/100:ℝ)).filter
    fun i => l^(98/100:ℝ) ≤ r (w.d+i)
  let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
  let price (i : ℕ) := ε * Real.sqrt
    (min (l/idealColourCutRadius w i) (idealColourCutRadius w i/l))
  have hCut (i : ℕ) (hi : i ∈ I) : idealColourCutRadius w i ≤ l^32 := ((hI i).mp hi).2
  have hRatio : l^(98/100:ℝ) ≤ l^(102/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hNear (i : ℕ) (hi : i ∈ M) :
      BroadTangentBound (broadNearHessian C w δ a j hl hf i) (price i) ∧
        Amplitude (broadNearDirection C w δ a j hl hf i) ∧
        c.hbar/l * normAmp (broadNearDirection C w δ a j hl hf i) ≤ price i := by
    obtain ⟨hi, hLower⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi, hUpper⟩ := Finset.mem_filter.mp hi
    exact (h i hLower (hCut i hi)).1 hUpper
  have hFar (i : ℕ) (hi : i ∈ N') :
      BroadTangentBound (fun v => broadKernelDirection C w i hl hf v.2) (price i) ∧
        Amplitude (newtonCubicVelocity C w i hl hf) ∧
        c.hbar/l * normAmp (newtonCubicVelocity C w i hl hf) ≤ price i := by
    obtain ⟨hi,hLower⟩ := Finset.mem_filter.mp hi
    exact (h i (hRatio.trans hLower) (hCut i hi)).2 hLower
  have hPrice (S : Finset ℕ) : ∑ i ∈ S, price i ≤ ε*8 := by
    unfold price
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (broad_half_sum w (zero_lt_one.trans_le hl) S) hε
  have hTotal : (∑ i ∈ M, price i) + (∑ i ∈ N', price i) ≤ 16*ε :=
    (add_le_add (hPrice M) (hPrice N')).trans_eq (by ring)
  have hNearSum := BroadTangentBound.sum M (fun i hi => (hNear i hi).1)
  have hFarSum := BroadTangentBound.sum N' (fun i hi => (hFar i hi).1)
  refine ⟨(hNearSum.add hFarSum).mono hTotal,?_⟩
  have hScale : 0 ≤ c.hbar/l := div_nonneg c.quantum.le (zero_le_one.trans hl)
  obtain ⟨hNearValid,hNearPrice⟩ := broad_amp_sum_price hScale M (fun i hi => (hNear i hi).2)
  obtain ⟨hFarValid,hFarPrice⟩ := broad_amp_sum_price hScale N' (fun i hi => (hFar i hi).2)
  have hDir : g = (∑ i ∈ M, broadNearDirection C w δ a j hl hf i) +
      ∑ i ∈ N', newtonCubicVelocity C w i hl hf := hg
  rw [hDir]
  exact (mul_le_mul_of_nonneg_left (normAmp_add_bound hNearValid hFarValid) hScale).trans
    (by rw [mul_add]; exact (add_le_add hNearPrice hFarPrice).trans hTotal)

end QG.Scalar.Dynamics.Radiation
