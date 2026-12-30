import QG.Scalar.Dynamics.Einstein.Opening.OpeningDiagonalPrice

/-! The diagonal price when the affine occupation factor is locally constant. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Scattering Fields Einstein
open private opening_diagonal_norm from QG.Scalar.Dynamics.Einstein.Opening.OpeningDiagonalPrice
open private opening_scalar_bounds from QG.Scalar.Dynamics.Einstein.Opening.OpeningScalarPrice
open private plateau_jets logTransition_smooth logTransition_left logTransition_right
  logFactor_eventually_comp logArgument logArgument_smooth logArgument_jet
  from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem broad_share_log_slope {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ K ≥ (0 : ℝ), ∀ j ≥ (2 : ℝ), ∀ q,
      |deriv (newtonColourLogFactor δ a j) q| * |q| ≤ K / Real.log j := by
  obtain ⟨K, hK, hBound⟩ :=
    plateau_jets 1 logTransition_smooth (show (-1/2 : ℝ) ≤ -1/4 by norm_num)
      (fun {_} => logTransition_left) (fun {_} => logTransition_right)
  have hK₀ := zero_le_one.trans hK
  refine ⟨K, hK₀, ?_⟩
  intro j hj q
  have hj₁ : 1 < j := (by norm_num : (1 : ℝ) < 2).trans_le hj
  have hLogPos := Real.log_pos hj₁
  by_cases hq : q = 0
  · simpa only [hq, abs_zero, mul_zero] using div_nonneg hK₀ hLogPos.le
  have hInner : DifferentiableAt ℝ (logArgument δ a j) q :=
    ((logArgument_smooth hδ ha j).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hq)).differentiableAt (by simp)
  have hOuter := logTransition_smooth.differentiable (by simp)
  have hLog := logArgument_jet hδ ha hj₁ hq 0
  simp only [zero_add, iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, pow_one] at hLog
  have hSlope := hBound 1 le_rfl (logArgument δ a j q)
  rw [iteratedDeriv_one] at hSlope
  rw [← Real.norm_eq_abs, (logFactor_eventually_comp hq).deriv_eq,
    deriv_comp q (hOuter _) hInner, norm_mul, hLog]
  calc
    _ ≤ K * (1 / Real.log j * |q|⁻¹) * |q| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSlope (by positivity)) (abs_nonneg _)
    _ = K / Real.log j := by field_simp [abs_ne_zero.mpr hq]

/-- The affine factor has zero derivative strictly below its first threshold. -/
theorem broad_share_affine (δ : ℝ) (hδ : 0 < δ) {j y : ℝ} (hj : 2 ≤ j)
    (hy : j^(1/64 : ℝ)*y < δ^2/4) : deriv (newtonColourAffineFactor δ j) y = 0 := by
  have hj₁ : 1 < j := (by norm_num : (1 : ℝ) < 2).trans_le hj
  have hCont : Continuous (fun t : ℝ => j^(1/64 : ℝ)*t) := continuous_id.const_mul _
  have hFlat : newtonColourAffineFactor δ j =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hCont.continuousAt.eventually_lt_const hy] with t ht
    have hCut := newtonColourCut_one δ 1 j 0 t hδ one_pos hj₁ le_rfl
      (by rw [mul_zero]; positivity) ht.le
    simpa [newtonColourAffineFactor, newtonColourCut] using hCut
  simpa using hFlat.deriv_eq

/-- If the affine derivative vanishes, the diagonal price retains the
inverse logarithm of the scheduled stage. -/
theorem broad_share_diagonal {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (j i : ℕ),
      c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt (r j))⁻¹ →
      ∀ {f : Amp} (hf : Amplitude f), (∀ p, Amplitude (weightAmp (labelWeight p) f)) →
        normAmp f ≤ 1 →
        ∀ (_hplateau : deriv (newtonColourAffineFactor δ (w.J i))
          (newtonProfileCentre c L (r j) ((w.J i)^32 / idealColourCutRadius w i) f) = 0),
        let g := broadNearDirection C w δ a j hL hf i
        let u := openingNearForce C w δ a j hL hf i
        normAmp (weightAmp (labelWeight m) (g-u)) ≤
          L * (K * (wickVertexDyadicStageLength (w.J i)^124 * openingLoad w i L f /
            Real.log (w.J i))) * normAmp (weightAmp (labelWeight (m+2)) f) := by
  obtain ⟨D, hD, scalar⟩ := opening_scalar_bounds C w
  obtain ⟨E, hE, slope⟩ := broad_share_log_slope hδ ha
  refine ⟨(2/c.hbar)*D*E, by positivity [c.quantum], ?_⟩
  intro L hL j i hB f hf hw hn hplateau g u
  let s := idealColourCutRadius w i
  let J := w.J i
  let χ := newtonColourLogFactor δ a J
  let ψ := newtonColourAffineFactor δ J
  let q := newtonProfileCentre c L (r j) (1/s) f
  let z := newtonProfileCentre c L (r j) (J^32/s) f
  let X := Complex.I • weightAmp (newtonChargeWeight c L (r j) (1/s)) f
  let V := Complex.I • weightAmp (newtonChargeWeight c L (r j) (J^32/s)) f
  let α := newtonCubicScalar C w i L f / L^2
  let M := normAmp (weightAmp (labelWeight (m+2)) f)
  let G := wickVertexDyadicStageLength J^124 * openingLoad w i L f
  let p (v : Amp) := normAmp (weightAmp (labelWeight m) v)
  have hG : 0 ≤ G :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (idealColourCut_stage w i).1) _)
      (openingLoad_nonneg ..)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hL₀ := zero_lt_one.trans_le hL
  have hJ : 2 ≤ J := (by norm_num : (2 : ℝ) ≤ 3).trans (w.stage i).1
  have hScalar : |α| * (L*(1/s))^2 ≤ D*G*|q| := by
    simpa only [G, mul_assoc] using (scalar hL i hB hf hn).2
  have hχ : |α| * |deriv χ q| * (L*(1/s))^2 ≤ D*E*(G / Real.log J) := calc
    _ = |deriv χ q| * (|α| * (L*(1/s))^2) := by ring
    _ ≤ |deriv χ q| * (D*G*|q|) := mul_le_mul_of_nonneg_left hScalar (abs_nonneg _)
    _ = D*G*(|deriv χ q| * |q|) := by ring
    _ ≤ D*G*(E / Real.log J) :=
      mul_le_mul_of_nonneg_left (slope J hJ q) (mul_nonneg hD hG)
    _ = _ := by ring
  obtain ⟨hX, hCap, _⟩ := (opening_charge_weights c L (r j) (1/s) hf hw).2 m
  have hV := (opening_charge_weights c L (r j) (J^32/s) hf hw).2 m |>.1
  have hDiag := opening_diagonal_norm c m hL₀ χ ψ q z α (newtonColourLogFactor_abs_le_one ..)
    (newtonColourAffineFactor_abs_le_one ..) hX hV
  have hψ : deriv ψ z = 0 := hplateau
  dsimp only at hDiag
  simp only [hψ, abs_zero, mul_zero, zero_mul, zero_add] at hDiag
  have hTerm : |α| * |deriv χ q| * p X ≤ D*E*(G / Real.log J)*M := calc
    _ ≤ |α| * |deriv χ q| * ((L*(1/s))^2 * M) := by
      have hLow := (QG.Scalar.Laboratory.newton_lower_label (Nat.le_add_right m 2) hf (hw (m+2))).2
      exact mul_le_mul_of_nonneg_left
        (hCap.trans (mul_le_mul_of_nonneg_left hLow (sq_nonneg _))) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hχ hM
  have he : g-u = (-(L*(2*(χ q * ψ z)*α*1))/c.hbar) • broadProfileDirection χ ψ q z X V :=
    add_sub_cancel_right _ u
  rw [he]
  refine hDiag.trans ((mul_le_mul_of_nonneg_left hTerm
    (by positivity [c.quantum] : 0 ≤ 2*L/c.hbar)).trans_eq ?_)
  change 2*L/c.hbar * (D*E*(G / Real.log J)*M) =
    L*((2/c.hbar)*D*E*(G / Real.log J))*M
  ring

end QG.Scalar.Dynamics.Radiation
