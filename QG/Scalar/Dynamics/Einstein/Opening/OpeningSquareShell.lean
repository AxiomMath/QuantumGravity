import QG.Scalar.Dynamics.Einstein.Opening.SquareShell

/-! The opening cutoff commutator for the full square-energy spectrum. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private square_spectral_exp_shell from QG.Scalar.Dynamics.Einstein.Opening.SquareShell
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private bbSub boundedAdd boundedSmul boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

variable {H : Hilbert}

set_option maxHeartbeats 1200000 in
/-- The capped exponential of the full square energy has a commutator supported
in the square window up to twice the cap when the shell width fits inside the cap. -/
theorem opening_square_shell {c : Constants} (S : Sectors H)
    {r ℓ D wSq R δ θ : ℝ} (hwSq : 0 < wSq) (hR : 2*wSq ≤ R)
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (T : Op H) :
    let SqSpectrum := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let W := wickVertexDyadic_clippedCountWeight S c.hbar r ℓ D
    let G := SqSpectrum.bounded (closingColourExpSymbol R θ)
    let P := SqSpectrum.P (Iic (2*R))
    (∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ a ∈ s, ∀ b ∈ t, 2*wSq ≤ |a-b|) → (SqSpectrum.P s).comp (T.comp (SqSpectrum.P t)) = 0) →
    (∀ x y : H.E, ‖⟪x, T y⟫_ℂ‖ ≤ δ * (‖W x‖ * ‖W y‖)) →
    ∀ x y : H.E, ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤
      (6 * δ * (Real.exp (2*θ*(2*wSq)) - 1)) *
        (‖W (P x)‖ * ‖W (P (G y))‖) := by
  intro SqSpectrum W G P hTransfer hForm x y
  have hR₀ : 0 ≤ R := by linarith
  -- Capping the observable keeps the exponential and can only shrink distances.
  let Sq := relativeEntry_countSquareEnergy c.hbar
  let B : ShellObservable ℝ :=
    { value := fun n k => min (Sq.value n k) R
      measurable := fun n => (Sq.measurable n).min measurable_const
      perm := fun n σ k => congrArg (fun z => min z R) (Sq.perm n σ k) }
  let E := B.spectral S
  let clamp (a : ℝ) := min a R
  have hClamp : Measurable clamp := measurable_id.min measurable_const
  have hEvent {s : Set ℝ} (hs : MeasurableSet s) : E.P s = SqSpectrum.P (clamp ⁻¹' s) := by
    apply ContinuousLinearMap.ext
    intro v
    apply S.ext
    intro n
    filter_upwards [B.spectral_event S s hs n v,
      Sq.spectral_event S (clamp ⁻¹' s) (hClamp hs) n v] with k hB hSq
    change S.wave n (E.P s v) k = S.wave n (SqSpectrum.P (clamp ⁻¹' s) v) k
    rw [hB, hSq]
    by_cases hk : clamp (Sq.value n k) ∈ s
    · simp only [ite_eq_left (show B.value n k ∈ s from hk),
        ite_eq_left (show Sq.value n k ∈ clamp ⁻¹' s from hk)]
    · simp only [ite_eq_right (show B.value n k ∉ s from hk),
        ite_eq_right (show Sq.value n k ∉ clamp ⁻¹' s from hk)]
  have hFull (v : H.E) : E.P (Icc 0 R) v = v := by
    apply S.ext
    intro n
    filter_upwards [B.spectral_event S (Icc 0 R) measurableSet_Icc n v] with k hB
    have hSq : 0 ≤ Sq.value n k := by
      change 0 ≤ ∑ i : Fin n, (c.hbar * ‖k i‖)^2
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hk : B.value n k ∈ Icc 0 R := ⟨le_min hSq hR₀, min_le_right _ _⟩
    rw [hB, ite_eq_left hk]
  have hBand {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hSep : ∀ a ∈ s, ∀ b ∈ t, 2*wSq ≤ |a-b|) :
      (E.P s).comp (T.comp (E.P t)) = 0 := by
    rw [hEvent hs, hEvent ht]
    refine hTransfer (hClamp hs) (hClamp ht) (fun a ha b hb => (hSep _ ha _ hb).trans ?_)
    simpa only [clamp, sub_self, abs_zero, max_eq_left (abs_nonneg (a-b))] using
      abs_min_sub_min_le_max a R b R
  let g := closingColourExpSymbol R θ
  have hg : IsBoundedBorel g := closingColourExpSymbol_borel R hθ
  have hG : E.bounded g = G := by
    apply ContinuousLinearMap.ext
    intro v
    apply S.ext
    intro n
    filter_upwards [B.spectral_bounded S hg n v, Sq.spectral_bounded S hg n v] with k hB hSq
    change S.wave n (E.bounded g v) k = S.wave n (G v) k
    rw [hB, hSq]
    change g (min (Sq.value n k) R) • S.wave n v k = g (Sq.value n k) • S.wave n v k
    simp only [g, closingColourExpSymbol, min_eq_left (min_le_right (Sq.value n k) R)]
  have hCom {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
      W (E.bounded f v) = E.bounded f (W v) := by
    let N := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)
    let a := wickVertexDyadic_annularWeightSymbol (D/(c.hbar/(24*r*ℓ)))
    let Q := (S.fock c.hbar).energy.P (Iic D)
    have hQ : Q (E.bounded f v) = E.bounded f (Q v) := by
      have h := wickVertexDyadic_energyShell_commute S c.hbar B hf
        (indBB (measurableSet_Iic (a := D))) v
      rw [boundedInd _ measurableSet_Iic] at h
      exact h.symm
    change (N.spectral S).bounded a (Q (E.bounded f v)) =
      E.bounded f ((N.spectral S).bounded a (Q v))
    rw [hQ]
    exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S N B
      (wickVertexDyadic_annularWeightSymbol_borel _) hf).eq (Q v)
  have hBound := square_spectral_exp_shell E (show 0 < 2*wSq by positivity) hδ hθ T W
    (fun v => congrArg W (hFull v)) hCom hForm hBand (P x) (P y)
  change ‖⟪P x, (E.bounded g) (T (P y)) - T ((E.bounded g) (P y))⟫_ℂ‖ ≤
    (6 * δ * (Real.exp (2*θ*(2*wSq)) - 1)) *
      (‖W (P x)‖ * ‖W ((E.bounded g) (P y))‖) at hBound
  rw [hG] at hBound
  -- Subtract the constant value above the cap before using the transfer width.
  let A := SqSpectrum.P (Iic R)
  let O := SqSpectrum.P (Ioi (2*R))
  let capValue : ℂ := Real.exp (θ*R)
  let K := G - capValue • (1 : Op H)
  let k := g - capValue • (1 : ℝ → ℂ)
  have hk : IsBoundedBorel k := bbSub hg (bbSmul capValue bbOne)
  have hK : K = SqSpectrum.bounded k := by
    apply ContinuousLinearMap.ext
    intro v
    change G v - capValue • v = SqSpectrum.bounded k v
    rw [show k = g - capValue • (1 : ℝ → ℂ) from rfl,
      boundedSub SqSpectrum hg (bbSmul capValue bbOne), boundedSmul SqSpectrum capValue bbOne, boundedOne]
  have hAK : A * K = K := by
    rw [hK]
    apply ContinuousLinearMap.ext
    intro v
    change SqSpectrum.P (Iic R) (SqSpectrum.bounded k v) = SqSpectrum.bounded k v
    rw [← boundedInd SqSpectrum measurableSet_Iic, boundedMul SqSpectrum (indBB measurableSet_Iic) hk]
    have hSymbol : ind (Iic R) * k = k := by
      funext a
      by_cases ha : a ∈ Iic R
      · simp [ind, ha]
      · have hRa : R ≤ a := le_of_lt (lt_of_not_ge (show ¬ a ≤ R from ha))
        simp [ind, ha, k, g, closingColourExpSymbol, capValue, min_eq_right hRa]
    rw [hSymbol]
  have hKA : K * A = K := by
    calc
      K * A = A * K := by
        apply ContinuousLinearMap.ext
        intro v
        change K (A v) = A (K v)
        rw [hK]
        exact (wickVertexDyadic_event_multiplier SqSpectrum measurableSet_Iic hk v).symm
      _ = K := hAK
  have hSub : Iic R ⊆ Iic (2*R) := Iic_subset_Iic.mpr (by linarith)
  have hPA : P * A = A := by
    change SqSpectrum.P (Iic (2*R)) * SqSpectrum.P (Iic R) = _
    rw [← SqSpectrum.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hSub]
  have hAP : A * P = A := by
    change SqSpectrum.P (Iic R) * SqSpectrum.P (Iic (2*R)) = _
    rw [← SqSpectrum.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_left.mpr hSub]
  have hPK : P * K = K := by rw [← hAK, ← mul_assoc, hPA]
  have hKP : K * P = K := by rw [← hKA, mul_assoc, hAP]
  have hPO : P + O = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change SqSpectrum.P (Iic (2*R)) v + SqSpectrum.P (Ioi (2*R)) v = v
    have hSymbol : ind (Iic (2*R)) + ind (Ioi (2*R)) = (1 : ℝ → ℂ) := by
      funext a
      by_cases ha : a ≤ 2*R
      · simp [ind, ha, not_lt_of_ge ha]
      · simp [ind, ha, lt_of_not_ge ha]
    rw [← boundedInd SqSpectrum measurableSet_Iic, ← boundedInd SqSpectrum measurableSet_Ioi,
      ← boundedAdd SqSpectrum (indBB measurableSet_Iic) (indBB measurableSet_Ioi), hSymbol, boundedOne]
  have hOTA : O * (T * A) = 0 := by
    change (SqSpectrum.P (Ioi (2*R))).comp (T.comp (SqSpectrum.P (Iic R))) = 0
    apply hTransfer measurableSet_Ioi measurableSet_Iic
    intro a ha b hb
    exact (show 2*wSq ≤ a-b by linarith [mem_Ioi.mp ha, mem_Iic.mp hb]).trans (le_abs_self _)
  have hATO : A * (T * O) = 0 := by
    change (SqSpectrum.P (Iic R)).comp (T.comp (SqSpectrum.P (Ioi (2*R)))) = 0
    apply hTransfer measurableSet_Iic measurableSet_Ioi
    intro a ha b hb
    rw [abs_sub_comm]
    exact (show 2*wSq ≤ b-a by linarith [mem_Iic.mp ha, mem_Ioi.mp hb]).trans (le_abs_self _)
  have hOTK : O * (T * K) = 0 := by
    rw [← hAK, ← mul_assoc T A K, ← mul_assoc O (T * A) K, hOTA, zero_mul]
  have hKTO : (K * T) * O = 0 := by
    rw [mul_assoc, ← hKA, mul_assoc, hATO, mul_zero]
  have hPTK : P * (T * K) = T * K := by
    calc
      _ = (P + O) * (T * K) := by rw [add_mul, hOTK, add_zero]
      _ = _ := by rw [hPO, one_mul]
  have hKTP : (K * T) * P = K * T := by
    calc
      _ = (K * T) * (P + O) := by rw [mul_add, hKTO, add_zero]
      _ = _ := by rw [hPO, mul_one]
  have hComm : G * T - T * G = K * T - T * K := by
    simp only [K, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have hCut : G * T - T * G = P * (G * T - T * G) * P := by
    rw [hComm, mul_sub P (K * T) (T * K), sub_mul (P * (K * T)) (P * (T * K)) P,
      ← mul_assoc P K T, hPK, hKTP, hPTK, mul_assoc T K P, hKP]
  have hRead := DFunLike.congr_fun hCut y
  change G (T y) - T (G y) = P (G (T (P y)) - T (G (P y))) at hRead
  have hSelf : P.adjoint = P := SqSpectrum.symm _ measurableSet_Iic
  have hPG : P (G y) = G (P y) :=
    wickVertexDyadic_event_multiplier SqSpectrum measurableSet_Iic hg y
  rw [hRead, ← ContinuousLinearMap.adjoint_inner_left, hSelf, hPG]
  exact hBound

end QG.Scalar.Dynamics.Einstein
