import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedAdditiveSymbol
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureBoundedSpectralDerivative

/-! The polarized logarithmic frequency on a compact occupation band. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert} {hbar : ℝ}

private theorem occupationDiff_pow {a b : ℂ} {q : ℕ → ℂ} {c : ℕ → ℂ} (n : ℕ)
    (hq : Tendsto q atTop (𝓝 a))
    (hs : Tendsto (fun j => c j * (q j - a)) atTop (𝓝 b)) :
    Tendsto (fun j => c j * (q j ^ n - a ^ n)) atTop
      (𝓝 ((n : ℂ) * a ^ (n-1) * b)) := by
  have hprod := tendsto_finsetSum (Finset.range n) fun i _ =>
    (hq.pow i).mul (tendsto_const_nhds (x := a ^ (n-1-i)))
  have hsum : (∑ i ∈ Finset.range n, a ^ i * a ^ (n-1-i)) = (n : ℂ) * a ^ (n-1) := by
    calc
      _ = ∑ _i ∈ Finset.range n, a ^ (n-1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hsum] at hprod
  apply (hprod.mul hs).congr
  intro j
  rw [← geom_sum₂_mul]
  ring

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed logarithmic matrix entry on the exact amplified Fock spectrum.
Only the right input needs bounded one-particle logarithmic support. -/
theorem amplifiedOccupation_boundedLog_pair (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E)))
    (n m : ℕ) (a : dialScreen)
    (ha : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, k ∈ band freq m) :
    ∃ p : dialScreen, ∃ z : H.E,
      Graph (amplifiedLogSpectrum KR).operator a p ∧
      Graph (W.mult (fun w => (Real.log w : ℂ))) (screenExpOccupation F n a) z ∧
      ∀ b : dialScreen, ⟪screenExpOccupation F n b, z⟫_ℂ =
        ((n : ℂ) / n.factorial) * (⟪b,p⟫_ℂ * ⟪b,a⟫_ℂ ^ (n-1)) := by
  obtain ⟨g,_,hg,hgW⟩ := amplifiedOccupation_boundedOrbit F KR W hW hGraph n m a ha
  have hlog := amplifiedOccupation_logSupport F KR W hW hGraph n m a ha
  let t := occupationDerivativeStep
  let c (j : ℕ) : ℂ := ((t j)⁻¹ : ℝ)
  let v := screenExpOccupation F n a
  have hBand : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, |k| ≤ (m : ℝ) := by
    simpa only [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs] using ha
  obtain ⟨p,hp,hpLim⟩ := boundedSpectralOrbit_derivative (amplifiedLogSpectrum KR) measurable_id
    hBand (fun j => g (t j)) (fun j => hg (t j))
  have hu (j : ℕ) : Graph (W.mult (fun w => (Real.exp (t j * Real.log w) : ℂ)))
      v (screenExpOccupation F n (g (t j))) := by
    apply (graphCongr W (by fun_prop) (by fun_prop) ?_).mpr (hgW _ (occupationDerivativeStep_pos j).le)
    filter_upwards [hlog] with w hw
    rw [Real.rpow_def_of_pos hw.1, mul_comm]
  obtain ⟨z,hz,hzLim⟩ := boundedSpectralOrbit_derivative W Real.measurable_log
    (hlog.mono fun _ hw => hw.2.1) (fun j => screenExpOccupation F n (g (t j))) hu
  refine ⟨p,z,hp,hz,fun b => ?_⟩
  have ht : Tendsto (fun j => (t j : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    change Tendsto (Complex.ofReal ∘ occupationDerivativeStep) atTop (𝓝 ((0 : ℝ) : ℂ))
    exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp occupationDerivativeStep_tendsto
  have hgLim : Tendsto (fun j => g (t j)) atTop (𝓝 a) := by
    have hv := (ht.smul hpLim).const_add a
    simp only [zero_smul, add_zero] at hv
    apply hv.congr
    intro j
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (occupationDerivativeStep_pos j).ne',
      Complex.ofReal_one, one_smul, add_sub_cancel]
  let q (j : ℕ) := ⟪b,g (t j)⟫_ℂ
  have hq : Tendsto q atTop (𝓝 ⟪b,a⟫_ℂ) := tendsto_const_nhds.inner hgLim
  have hs : Tendsto (fun j => c j * (q j - ⟪b,a⟫_ℂ)) atTop (𝓝 ⟪b,p⟫_ℂ) := by
    have hi : Tendsto (fun j => ⟪b, (c j) • (g (t j) - a)⟫_ℂ) atTop (𝓝 ⟪b,p⟫_ℂ) :=
      tendsto_const_nhds.inner hpLim
    apply hi.congr
    intro j
    exact (inner_smul_right (𝕜 := ℂ) b (g (t j) - a) (c j)).trans
      (congrArg (fun x : ℂ => c j * x) (inner_sub_right (𝕜 := ℂ) b (g (t j)) a))
  have hF : Tendsto (fun j => ⟪screenExpOccupation F n b,
      (c j) • (screenExpOccupation F n (g (t j)) - v)⟫_ℂ) atTop
        (𝓝 ⟪screenExpOccupation F n b,z⟫_ℂ) := tendsto_const_nhds.inner hzLim
  dsimp only [v] at hF
  simp only [inner_smul_right, inner_sub_right, screenExpOccupation_inner] at hF
  have hP := (occupationDiff_pow n hq hs).div_const (n.factorial : ℂ)
  have he (j : ℕ) : c j * (q j ^ n / (n.factorial : ℂ) - ⟪b,a⟫_ℂ ^ n / (n.factorial : ℂ)) =
      c j * (q j ^ n - ⟪b,a⟫_ℂ ^ n) / (n.factorial : ℂ) := by ring
  simp only [← he] at hP
  have hEq := tendsto_nhds_unique hF hP
  rw [hEq]
  ring

end QG.Scalar.Laboratory.Enlargement
