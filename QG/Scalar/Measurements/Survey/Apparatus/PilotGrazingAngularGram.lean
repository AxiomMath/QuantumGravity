import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalNarrowFrame

/-! Finite synthesis of the actual band witnesses and its quantitative
transport through the real correction of the reciprocal register. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Boson.Labels Canonical Canonical.StationSources Canonical.StationPlacement
open private ampLp_sum_real from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointTensorGram
open private rawTensorFourier_eq_sum from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredGram

set_option autoImplicit false
set_option maxHeartbeats 2000000

private abbrev BandCoefficients := (l : ℕ) → Fin (2*l+1) → ℝ → ℂ

private def bandApproximation (H : Harmonics) (A : Annulus) : BandCoefficients →ₗ[ℝ] Amp where
  toFun coeff p := Sum.elim (fun ij =>
    ∑ l ∈ A.band.attach, ∑ j : Fin (2*l.val+1), coeff l.val j ‖p‖ *
      (tensorHarmonic H
        ⟨.odd, l.val, j, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩
        (direction p) ij.1 ij.2 : ℂ)) (fun _ => 0)
  map_add' x y := by
    funext p i
    cases i <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext p i
    cases i <;> simp [Complex.real_smul, Finset.mul_sum, mul_assoc]

private theorem normAmp_sum_real {I : Type*} [Fintype I] (f : I → Amp)
    (hf : ∀ j, Amplitude (f j)) (a : I → ℝ) :
    Amplitude (∑ j, a j • f j) ∧
      normAmp (∑ j, a j • f j) ≤ ∑ j, |a j| * normAmp (f j) := by
  obtain ⟨hv, he⟩ := ampLp_sum_real Finset.univ f hf a
  refine ⟨hv, ?_⟩
  rw [← ampLp_norm hv, he]
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm (hf _)] using
    norm_sum_le Finset.univ (fun j => (a j : ℂ) • ampLp (f j))

private theorem angularTail_mono {H : Harmonics} {A : Annulus} {a : Amp} {D D' : ℝ}
    (h : angularTail H D A a) (hD : D ≤ D') : angularTail H D' A a := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, h3.trans hD⟩

theorem grazingAngularTail_sum {I : Type*} [Fintype I] (H : Harmonics) (A : Annulus)
    (f : I → Amp) (a : I → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (tails : ∀ j, angularTail H D A (f j)) :
    angularTail H (D * Real.sqrt (Fintype.card I : ℝ) * grazingSlotNorm a) A
      (∑ j, a j • f j) := by
  choose c h1 h2 h3 using tails
  let P := bandApproximation H A
  let u : I → Amp := fun j => P (c j)
  have hA : ∀ j, Amplitude (u j) := h1
  have hE : ∀ j, Amplitude (f j - u j) := h2
  have hBound : ∀ j, normAmp (f j - u j) ≤ D := h3
  refine ⟨∑ j, a j • c j, ?_⟩
  change Amplitude (P _) ∧ Amplitude (_ - P _) ∧ normAmp (_ - P _) ≤ _
  rw [map_sum]
  simp only [map_smul, ← Finset.sum_sub_distrib, ← smul_sub, ← show ∀ j, u j = P (c j) from fun _ => rfl]
  have hN := normAmp_sum_real (fun j => f j - u j) hE a
  refine ⟨(normAmp_sum_real u hA a).1, hN.1, hN.2.trans ?_⟩
  calc
    _ ≤ ∑ j, |a j| * D := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hBound j) (abs_nonneg _)
    _ = (∑ j, |a j|) * D := (Finset.sum_mul ..).symm
    _ ≤ (grazingSlotNorm a * Real.sqrt (Fintype.card I : ℝ)) * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      simpa [grazingSlotNorm, sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |a j|) (fun _ => 1)
    _ = _ := by ring

private def grazingWeightedAmpLinear (v : Space3 → ℝ) : Amp →ₗ[ℝ] Amp where
  toFun f := weightedAmp f v
  map_add' f g := by funext k i; simp [weightedAmp]
  map_smul' a f := by funext k i; simp [weightedAmp, Complex.real_smul, mul_left_comm]

/-- Uniform raw bounds on any fixed radial multiplier transport to the actual
installed tensor synthesis using the lower unweighted Gram. -/
theorem grazingInstalled_angularTail_of_rawGram {c : Constants} {x : Realized c} {w : Field x}
    (E : BumpFrame w) (T : Fin E.n → TT) (H : Harmonics) (A : Annulus)
    (v : Space3 → ℝ) {L K g D : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hg : 0 < g) (hD : 0 ≤ D)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (span : ∀ j, ((E.tensor j, 0) : Slice) ∈ Submodule.span ℝ (Set.range fun i => ((T i, 0) : Slice)))
    (lower : ∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a))
    (tails : ∀ j, angularTail H D A (weightedAmp (fourierSlice ((T j, 0) : Slice)) v))
    (a : Fin E.n → ℝ) :
    angularTail H (D * Real.sqrt (E.n : ℝ) * (grazingSlotNorm a / g)) A
      (weightedAmp (grazingTensorFourier E a) v) := by
  obtain ⟨correct, install⟩ := grazingInstalled_correction_of_span E T span
  have he : grazingTensorFourier E a = rawTensorFourier T (correct a) := by
    rw [grazingTensorFourier, install]
    rfl
  have ha : grazingSlotNorm (correct a) ≤ grazingSlotNorm a / g := by
    apply (le_div_iff₀ hg).2
    simpa only [mul_comm _ g, ← he, grazingTensorFourier_norm E hL hK axes] using lower (correct a)
  have hs := grazingAngularTail_sum H A _ (correct a) hD tails
  apply angularTail_mono _ (mul_le_mul_of_nonneg_left ha (by positivity))
  change angularTail H _ A (grazingWeightedAmpLinear v (grazingTensorFourier E a))
  rw [he, rawTensorFourier_eq_sum, map_sum]
  simp only [map_smul]
  rw [Fintype.card_fin] at hs
  exact hs

private theorem angularTail_smul {H : Harmonics} {A : Annulus} {f : Amp} {D : ℝ}
    (z : ℂ) (h : angularTail H D A f) : angularTail H (‖z‖ * D) A (z • f) := by
  obtain ⟨c, ha, he, hb⟩ := h
  let P := bandApproximation H A
  change Amplitude (P c) at ha
  change Amplitude (f - P c) at he
  change normAmp (f - P c) ≤ D at hb
  refine ⟨z • c, ?_⟩
  have hp : P (z • c) = z • P c := by
    funext k i
    cases i <;> simp [P, bandApproximation, smul_eq_mul, Finset.mul_sum, mul_assoc]
  change Amplitude (P (z • c)) ∧ Amplitude (z • f - P (z • c)) ∧
    normAmp (z • f - P (z • c)) ≤ _
  rw [hp, ← smul_sub, ← ampLp_norm (amplitude_smul z he), ampLp_smul z he, norm_smul,
    ampLp_norm he]
  exact ⟨amplitude_smul z ha, amplitude_smul z he, mul_le_mul_of_nonneg_left hb (norm_nonneg _)⟩

private theorem grazingInstalled_angularWeightedColumn {c : Constants} {x : Realized c} {w : Field x}
    (E : BumpFrame w) (T : Fin E.n → TT) (H : Harmonics) (A : Annulus)
    (v : Space3 → ℝ) {L K g D B : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hg : 0 < g) (hD : 0 ≤ D)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (span : ∀ j, ((E.tensor j, 0) : Slice) ∈ Submodule.span ℝ (Set.range fun i => ((T i, 0) : Slice)))
    (lower : ∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a))
    (count : Real.sqrt (E.n : ℝ) ≤ B)
    (tails : ∀ j, angularTail H D A (weightedAmp (fourierSlice ((T j, 0) : Slice)) v))
    (j : Fin E.n) :
    angularTail H (D * B / g) A (weightedAmp (fourierSlice ((E.tensor j, 0) : Slice)) v) := by
  let a : Fin E.n → ℝ := Pi.single j 1
  have ha : grazingSlotNorm a = 1 := by
    simp [grazingSlotNorm, a, Pi.single_apply, ite_pow]
  have he : grazingTensorFourier E a = fourierSlice ((E.tensor j, 0) : Slice) := by
    simp [a, grazingTensorFourier, grazingTensorSlice, Pi.single_apply, ite_smul]
  have h := grazingInstalled_angularTail_of_rawGram E T H A v hL hK hg hD axes span lower tails a
  rw [ha, he] at h
  apply angularTail_mono h
  rw [← div_eq_mul_one_div]
  gcongr

/-- The two ordinary installed fields use the same selected tensor span and degree band.
The scaled error factors are exactly the field scales. -/
theorem grazingInstalled_angularFields_of_rawGram {c : Constants} {x : Realized c} {w : Field x}
    (E : BumpFrame w) (T : Fin E.n → TT) (H : Harmonics) (A : Annulus)
    {L K g Dq Dp B : ℝ} (hL : 0 < L) (hK : 0 < K) (hg : 0 < g)
    (hDq : 0 ≤ Dq) (hDp : 0 ≤ Dp)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (span : ∀ j, ((E.tensor j, 0) : Slice) ∈ Submodule.span ℝ (Set.range fun i => ((T i, 0) : Slice)))
    (lower : ∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a))
    (count : Real.sqrt (E.n : ℝ) ≤ B)
    (qtail : ∀ j, angularTail H Dq A
      (weightedAmp (fourierSlice ((T j, 0) : Slice)) positionWeight))
    (ptail : ∀ j, angularTail H Dp A
      (weightedAmp (fourierSlice ((T j, 0) : Slice)) momentumWeight))
    (j : Fin E.n) :
    angularTail H (‖fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)‖ * (Dq * B / g))
      A (E.q K j) ∧
    angularTail H (‖fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I‖ * (Dp * B / g))
      A (E.p K j) := by
  have hq := grazingInstalled_angularWeightedColumn E T H A positionWeight hL hK hg hDq
    axes span lower count qtail j
  have hp := grazingInstalled_angularWeightedColumn E T H A momentumWeight hL hK hg hDp
    axes span lower count ptail j
  have hz (d : Space3 → ℝ) : weightedSlice d (0 : Slice) = 0 := by
    funext k i
    simp [weightedSlice, fourierSlice_zero]
  have hqRep : E.q K j = (fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)) •
      weightedAmp (fourierSlice ((E.tensor j, 0) : Slice)) positionWeight := by
    rw [BumpFrame.q, amplitude_eq_weighted c.quantum]
    simp only [hz, smul_zero, add_zero, ← Complex.coe_smul, smul_smul]
    rw [mul_comm]
    rfl
  have hpRep : E.p K j = (fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I) •
      weightedAmp (fourierSlice ((E.tensor j, 0) : Slice)) momentumWeight := by
    rw [BumpFrame.p, amplitude_eq_weighted c.quantum]
    simp only [hz, zero_add, ← Complex.coe_smul, smul_smul]
    rw [show (Real.sqrt (c.hbar * K) : ℂ) * (fieldScale c.hbar * Complex.I) =
      fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I by ring]
    rfl
  exact ⟨hqRep ▸ angularTail_smul _ hq, hpRep ▸ angularTail_smul _ hp⟩

end QG.Scalar.Laboratory.NativePilotAdmission
