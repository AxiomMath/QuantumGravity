import QG.Scalar.Geometry.CalibrationNative.NativeCountLaw
import QG.Scalar.Geometry.CalibrationNative.NativePoissonTail
import QG.Spectral.Continuous
import QG.Canonical.BlackHoles.FittedOrbit
import QG.Scalar.Fields.Operators.PlateauFit
import QG.Boson.Vacuum

/-! Spectral cutoff leakage on the same coherent columns as the native fraction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Geometry.NativeCountCutoff
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open QG.Canonical.BH.FractionSymbol NativeCountLaw NativePoissonTail
open private bbSub boundedSub boundedNormSq from QG.Spectral.Continuous

private def plateauSymbol (b : Plateau) (j : ℕ) (scale : ℝ) (t : ℝ) : ℂ :=
  ((1 - b.taper j (t / scale) : ℝ) : ℂ)

/-- The complement of the actual taper is bounded by the strict tail at
its lower plateau edge, for the spectral law of that same vector. -/
theorem plateau_leak_sq {H : Hilbert} (N : Spectrum H) (b : Plateau) (j : ℕ)
    {scale : ℝ} (hs : 0 < scale) (u : H.E) :
    ‖u - b.window N j scale u‖ ^ 2 ≤ (N.law u).real (Ioi (scale * b.edge j)) := by
  let cutoff := plateauSymbol b j scale
  let μ := N.law u
  let A := Ioi (scale * b.edge j)
  have hcut : IsBoundedBorel cutoff := Fields.plateauWindow_borel b j scale
  have hOne : IsBoundedBorel (1 : ℝ → ℂ) := bbConst 1
  change ‖u - N.bounded cutoff u‖ ^ 2 ≤ μ.real A
  have hSub := boundedSub N hOne hcut u
  rw [boundedOne N u] at hSub
  rw [← hSub]
  rw [boundedNormSq N (bbSub hOne hcut)]
  have hIndicator : (∫ t, A.indicator (fun _ => (1 : ℝ)) t ∂μ) = μ.real A := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one]
  rw [← hIndicator]
  let := N.finite u
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
  refine Eventually.of_forall fun t => ?_
  change ‖(1 : ℂ) - cutoff t‖ ^ 2 ≤ A.indicator (fun _ => (1 : ℝ)) t
  have hc : (1 : ℂ) - cutoff t = ↑(b.taper j (t / scale)) := by simp [cutoff, plateauSymbol]
  obtain ⟨h₀, h₁⟩ := Fields.step_bounds (b.smooth j).2 (t / scale)
  rw [hc, Complex.norm_real, Real.norm_of_nonneg h₀]
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht]
    exact pow_le_one₀ h₀ h₁
  · have ht' : t / scale ≤ b.edge j := (div_le_iff₀ hs).mpr (by simpa [A, mul_comm] using ht)
    rw [indicator_of_notMem ht, (b.smooth j).2.2.2.2.1 _ ht', zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The actual coherent cutoff comparison uses the measured count mean
in the placement condition. No count law for the mesh alone is used. -/
theorem coherent_plateau_leak {H : Hilbert} {h : ℝ} (F : Fock H h) (b : Plateau) (j : ℕ)
    {f : Amp} (hf : Amplitude f) {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hMean : rawMean F.number (F.D f F.o) ≤ r ^ 2 * (b.edge j - η)) :
    ‖F.D f F.o - b.window F.number j (r ^ 2) (F.D f F.o)‖ ≤
      Real.exp (-(r ^ 2 * η ^ 2 / (8 * b.edge j))) := by
  have hLaw := coherent_count_law F hf
  have hRate : rawMean F.number (F.D f F.o) = (countRate f : ℝ) := by
    unfold rawMean ScalarModel.firstMoment
    rw [hLaw]
    exact poisson_count_mean (countRate f)
  have hTail := plateau_leak_sq F.number b j (sq_pos_of_pos hr) (F.D f F.o)
  rw [hLaw] at hTail
  have hSquare := hTail.trans
    (poisson_scaled_upper_tail (countRate f) hr (b.smooth j).1 hη (hRate ▸ hMean))
  refine (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp ?_
  refine hSquare.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- On an active stage, an explicit scaled headroom inequality gives an
exponential bound in the actual large parameter. -/
theorem native_plateau_leak_active {c : Constants} {x : Realized c} (b : Plateau) (j : ℕ)
    {R η : ℝ} (ha : active R j) (hη : 0 < η) {z : Amp}
    (hz : Amplitude (r j • dilate (length c (r j)) z))
    (hMean : rawMean x.F.number (nativeVector (x := x) j z) ≤ (r j)^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r j * η^2) :
    ‖nativeVector (x := x) j z - b.window x.F.number j ((r j)^2) (nativeVector (x := x) j z)‖ ≤
      Real.exp (-(R / 32)) := by
  have hr : 0 < r j := by unfold r; positivity
  refine (coherent_plateau_leak x.F b j hz hr hη hMean).trans (Real.exp_le_exp.mpr ?_)
  have hBound : r j / 8 ≤ (r j)^2 * η^2 / (8 * b.edge j) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (b.smooth j).1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hMargin hr.le]
  linarith [ha.1]

/-- If the upper plateau edge is below a sharp cap, both sides of the
actual taper lie in that cap exactly. This allows a bounded finite-count
representative of a form to be used within the guarded sandwich. -/
theorem plateau_supported_below {H : Hilbert} (N : Spectrum H) (b : Plateau) (j : ℕ)
    {scale cap : ℝ} (hs : 0 < scale) (hCap : scale * (2 * b.edge j) ≤ cap) :
    let P := N.P (Iic cap)
    let T := b.window N j scale
    P * T = T ∧ T * P = T := by
  let cutoff := plateauSymbol b j scale
  have hCut : IsBoundedBorel cutoff := Fields.plateauWindow_borel b j scale
  have hProd : ind (Iic cap) * cutoff = cutoff := by
    funext t
    by_cases ht : t ≤ cap
    · simp [ind, ht]
    · have hAbove : 2 * b.edge j ≤ t / scale := (le_div_iff₀ hs).mpr (by
        simpa only [mul_comm (2 * b.edge j) scale] using hCap.trans (le_of_not_ge ht))
      have hZero := (b.smooth j).2.2.2.2.2 _ hAbove
      simp [ind, ht, cutoff, plateauSymbol, hZero]
  constructor
  · ext u
    change N.P (Iic cap) (N.bounded cutoff u) = N.bounded cutoff u
    rw [← boundedInd N measurableSet_Iic, boundedMul _ (indBB measurableSet_Iic) hCut, hProd]
  · ext u
    change N.bounded cutoff (N.P (Iic cap) u) = N.bounded cutoff u
    rw [← boundedInd N measurableSet_Iic, boundedMul _ hCut (indBB measurableSet_Iic), mul_comm, hProd]

/-- Resolving both outer cutoffs in the diagonal of a bounded middle
operator costs twice its norm times the coherent tail in vector norm. -/
theorem sandwich_diag_le {H : Hilbert} {T M : Op H} (hT : T.adjoint = T)
    (hContract : ‖T‖ ≤ 1) (u : H.E) :
    ‖ev u (T * M * T) - ev u M‖ ≤ 2 * ‖M‖ * ‖u‖ * ‖u - T u‖ := by
  have hTu : ‖T u‖ ≤ ‖u‖ := (T.le_opNorm u).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hContract (norm_nonneg u))
  unfold ev
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left, hT]
  have hSplit : ⟪T u, M (T u)⟫_ℂ - ⟪u, M u⟫_ℂ =
      ⟪T u, M (T u - u)⟫_ℂ + ⟪T u - u, M u⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left, sub_add_sub_cancel]
  rw [hSplit]
  calc
    _ ≤ ‖⟪T u, M (T u - u)⟫_ℂ‖ + ‖⟪T u - u, M u⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u‖ * (‖M‖ * ‖T u - u‖) + ‖T u - u‖ * (‖M‖ * ‖u‖) := by
      apply add_le_add
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul hTu (M.le_opNorm _) (norm_nonneg _) (norm_nonneg _))
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))
    _ = _ := by rw [norm_sub_rev (T u) u]; ring

/-- This applies to the installed operator by an explicit identification
with its two plateau cutoffs around the supplied bounded middle `M`.
It leaves the construction of that middle and its operator estimate open. -/
theorem native_read_uncut_le_active {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} (d : Canonical.BH.HighClock x f J) (j : ℕ) {R η : ℝ} (ha : active R j) (hη : 0 < η)
    {z : Amp} (hz : Amplitude (r j • dilate (length c (r j)) z)) {M : Op x.H}
    (hMean : rawMean x.F.number (nativeVector (x := x) j z) ≤
      (r j)^2 * (d.data.windows.counts.edge j - η))
    (hMargin : d.data.windows.counts.edge j ≤ r j * η^2)
    (hZ : let T := d.data.windows.counts.window x.F.number j ((r j)^2)
      d.data.windows.Z j = T * M * T) :
    |QG.Canonical.BH.nativeRead d j true z - (ev (nativeVector (x := x) j z) M).re| ≤
      2 * ‖M‖ * Real.exp (-(R / 32)) := by
  let b := d.data.windows.counts
  let u := nativeVector (x := x) j z
  let T := b.window x.F.number j ((r j)^2)
  have hTail := native_plateau_leak_active b j ha hη hz hMean hMargin
  have hU : ‖u‖ = 1 := by
    unfold u nativeVector
    rw [(x.F.D (r j • dilate (length c (r j)) z)).norm_map]
    have he := congrArg Complex.re (vacuum_unit x.F)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he)
  change |(ev u (d.data.windows.Z j)).re - (ev u M).re| ≤ _
  rw [hZ]
  have hReal : |(ev u (T * M * T)).re - (ev u M).re| ≤ ‖ev u (T * M * T) - ev u M‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  refine hReal.trans ?_
  have hWindow := Fields.plateauWindow_spec b x.F.number j ((r j)^2)
  have hT : T.adjoint = T := hWindow.1
  have hSandwich := sandwich_diag_le hT hWindow.2.2.1 u (M := M)
  rw [hU, mul_one] at hSandwich
  exact hSandwich.trans (mul_le_mul_of_nonneg_left hTail (by positivity))

end QG.Scalar.Geometry.NativeCountCutoff
