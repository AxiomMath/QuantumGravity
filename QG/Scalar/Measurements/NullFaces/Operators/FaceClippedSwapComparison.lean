import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedColumn
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedGenerator
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveGroup

/-! The common-height comparison on the ordinary passive cut and its full column. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

variable {H Y : Hilbert}

open private faceAuxiliaryAmplifyUnitary from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedComparison

/-- Generator information at a fixed family and fixed total dyadic cut.
The first estimate is the ordinary minus replacement weighted error.
The last two fields concern only removing spectral clamps at this family. -/
structure FaceFixedCutSwapGenerator (U : ℝ → Unitary Y Y) (P : Op Y) (B : ℕ → Op Y)
    (η : ℝ) where
  ordinary : Op Y
  ordinarySelfAdjoint : IsSelfAdjoint ordinary
  replacement : Op Y
  derivative : ∀ v, P v = v → ∀ t,
    HasDerivAt (fun q => U q v) (Complex.I • ordinary (U t v)) t
  weightedError : ∀ v, P v = v → ‖ordinary v - replacement v‖ ≤ η * ‖v‖
  clipLimit : ∀ v, P v = v → Tendsto (fun n => B n v) atTop (𝓝 (replacement v))
  clipBound : ∃ M ≥ 0, ∀ n v, P v = v → ‖B n v - replacement v‖ ≤ M * ‖v‖

private theorem faceFixedCut_ordinary_eq
    {U : ℝ → Unitary Y Y} {P : Op Y} {B : ℕ → Op Y} {η : ℝ}
    (G : FaceFixedCutSwapGenerator U P B η) (h₀ : ∀ v : Y.E, U 0 v = v)
    (hContinuous : ∀ v : Y.E, Continuous (fun t => U t v))
    (v : Y.E) (hv : P v = v) (t : ℝ) :
    U t v = faceClippedUnitary G.ordinary G.ordinarySelfAdjoint t v := by
  have h := faceClippedDuhamel G.ordinary G.ordinarySelfAdjoint U v
    (fun q => G.ordinary (U q v)) t (h₀ v) (fun q _ => G.derivative v hv q)
    (G.ordinary.continuous.comp (hContinuous v))
  simp only [sub_self, smul_zero, map_zero, intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 1200000 in
/-- On the same conserved cut in both copies, every sufficiently large
common clipping height gives the graph comparison on both columns. -/
theorem faceClippedSwap_eventually_graphBound
    (U : ℝ → Unitary Y Y) (P : Op Y) (B : ℕ → Op Y) (hB : ∀ n, IsSelfAdjoint (B n))
    (hP : P * P = P) (hComm : ∀ q (v : Y.E), P (U q v) = U q (P v))
    (h₀ : ∀ v : Y.E, U 0 v = v) (hContinuous : ∀ v : Y.E, Continuous (fun t => U t v))
    (o : Y.E) (z : (joint Y ℕ).E) (ho : P o = o) (hz : ∀ j, P (z j) = z j)
    (hoNorm : ‖o‖ ≤ 1) (hzNorm : ‖z‖ ≤ 1)
    {t η κ : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (hκ : 0 < κ)
    (G : FaceFixedCutSwapGenerator U P B η) :
    ∀ᶠ n in atTop, FaceSwapGraphBound (G := Y) (L := joint Y ℕ) (U t) (faceClippedUnitary (B n) (hB n) t)
      (faceAuxiliaryAmplifyUnitary (U t))
      (faceClippedUnitary (H := joint Y ℕ) (amplify ℕ (B n)) (faceClippedAmplify_selfAdjoint (Y := Y) (B n) (hB n)) t)
      o z (t * η + κ) := by
  let V (q : ℝ) := faceAuxiliaryAmplifyUnitary (U q)
  have hIn (q : ℝ) : P (U q o) = U q o := by rw [hComm, ho]
  have hOut (q : ℝ) (j : ℕ) : P (V q z j) = V q z j := by
    change P (U q (z j)) = U q (z j)
    rw [hComm, hz]
  have hV (q : ℝ) : V q z = faceClippedUnitary (H := joint Y ℕ) (amplify ℕ G.ordinary)
      (faceClippedAmplify_selfAdjoint (Y := Y) G.ordinary G.ordinarySelfAdjoint) q z := by
    apply lp.ext
    funext j
    change U q (z j) = _
    rw [faceClippedColumn_evaluation]
    exact faceFixedCut_ordinary_eq G h₀ hContinuous (z j) (hz j) q
  have hDz (q : ℝ) : HasDerivAt (fun p => V p z)
      (Complex.I • amplify ℕ G.ordinary (V q z)) q := by
    simp_rw [hV]
    exact faceClippedUnitary_deriv (H := joint Y ℕ) _ _ z q
  have hVz : Continuous (fun q => V q z) :=
    continuous_iff_continuousAt.mpr fun q => (hDz q).continuousAt
  have hVzero : V 0 z = z := lp.ext (funext fun j => h₀ (z j))
  obtain ⟨M, hM, hBound⟩ := G.clipBound
  have hCLin := faceClipping_integral_tendsto B G.replacement (fun q => U q o) (hContinuous o)
    ht (fun q _ => G.clipLimit _ (hIn q))
    (fun n q _ => by
      rw [norm_sub_rev]
      exact (hBound n _ (hIn q)).trans (mul_le_of_le_one_right hM
        (by simpa only [(U q).norm_map] using hoNorm)))
  have hCLout := faceClipping_integral_tendsto (H := joint Y ℕ) (fun n => amplify ℕ (B n))
    (amplify ℕ G.replacement) (fun q => V q z) hVz ht
    (fun q _ => faceClippedColumn_tendsto P G.replacement hP B hM G.clipLimit hBound _ (hOut q))
    (fun n q _ => by
      rw [norm_sub_rev]
      exact (faceClippedColumn_bound (B n) G.replacement P hM (hBound n) _ (hOut q)).trans
        (mul_le_of_le_one_right hM (by simpa only [(V q).norm_map] using hzNorm)))
  filter_upwards [(tendsto_order.mp hCLin).2 κ hκ, (tendsto_order.mp hCLout).2 κ hκ]
    with n hni hno
  refine ⟨?_, ?_⟩
  · exact faceClippedDuhamel_additive_bound (B n) (hB n) G.ordinary G.replacement U o ht
      (h₀ o) (hContinuous o) (fun q _ => G.derivative o ho q)
      (fun q _ => (G.weightedError _ (hIn q)).trans
        (mul_le_of_le_one_right hη (by simpa only [(U q).norm_map] using hoNorm))) hni.le
  · exact faceClippedDuhamel_additive_bound (H := joint Y ℕ) (amplify ℕ (B n))
      (faceClippedAmplify_selfAdjoint (Y := Y) (B n) (hB n))
      (amplify ℕ G.ordinary) (amplify ℕ G.replacement) V z ht hVzero hVz
      (fun q _ => hDz q) (fun q _ =>
        (faceClippedColumn_bound G.ordinary G.replacement P hη G.weightedError _ (hOut q)).trans
          (mul_le_of_le_one_right hη (by simpa only [(V q).norm_map] using hzNorm))) hno.le

set_option maxHeartbeats 900000 in
theorem facePassiveClipped_exists {hbar : ℝ} {ι μ : Type} {u : ι → Amp} {s : Finset ι}
    (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (A₀ : Between H (joint H ℕ))
    (C : Spectrum Y) (D : ℝ) (z : (joint H ℕ).E) (hzNorm : ‖z‖ ≤ 1)
    (terms : Finset μ) (left : μ → Spectrum H) (right : μ → Spectrum (faceSelectedFock F u s))
    (coeff : μ → ℝ)
    (hWriter : ∀ i ∈ terms, ∀ j E, MeasurableSet E →
      Commute (faceWriterEntry A₀ j) ((left i).P E))
    (hComm : ∀ θ (E : Set ℝ), MeasurableSet E → ∀ v : Y.E,
      C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v))
    (ho : C.P (Iic D) (faceAuxiliaryInput F J F.o) = faceAuxiliaryInput F J F.o)
    (hz : ∀ j, C.P (Iic D) (faceAuxiliaryOutput F J z j) = faceAuxiliaryOutput F J z j)
    {η : ℝ} (hη : 0 ≤ η)
    (G : FaceFixedCutSwapGenerator (facePassivePath F hu hOrtho J) (C.P (Iic D))
      (fun n => faceClippedGenerator J terms left right coeff n) η) :
    ∀ κ > 0, ∃ (S' : Unitary Y Y) (U' : Unitary (joint Y ℕ) (joint Y ℕ)),
      (∀ x, U' (faceAuxiliaryWriter J A₀ x) = faceAuxiliaryWriter J A₀ (S' x)) ∧
      FaceSwapGraphBound (G := Y) (L := joint Y ℕ) (facePassiveUnusedSwap F hu hOrtho J) S'
        (facePassiveColumnSwap F J hu hOrtho) U'
        (faceAuxiliaryInput F J F.o) (faceAuxiliaryOutput F J z) ((Real.pi / 2) * η + κ) := by
  intro κ hκ
  let B (n : ℕ) := faceClippedGenerator J terms left right coeff n
  have hB (n : ℕ) : IsSelfAdjoint (B n) :=
    faceClippedGenerator_selfAdjoint J terms left right coeff (Nat.cast_nonneg n)
  have hP : C.P (Iic D) * C.P (Iic D) = C.P (Iic D) := by
    simpa only [inter_self] using (C.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic).symm
  have hF : ‖faceAuxiliaryInput F J F.o‖ ≤ 1 := by
    rw [(faceAuxiliaryInput F J).norm_map]
    have h := congrArg Complex.re (vacuum_unit F)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at h
    nlinarith [norm_nonneg F.o]
  have h := faceClippedSwap_eventually_graphBound (facePassivePath F hu hOrtho J) (C.P (Iic D))
    B hB hP (fun θ v => hComm θ _ measurableSet_Iic v)
    (fun v => by rw [facePassivePath_zero]; rfl) (facePassivePath_continuous F hu hOrtho J)
    (faceAuxiliaryInput F J F.o) (faceAuxiliaryOutput F J z) ho hz hF
    (by rwa [(faceAuxiliaryOutput F J).norm_map]) (by positivity : 0 ≤ Real.pi / 2) hη hκ G
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨faceClippedUnitary (B n) (hB n) (Real.pi / 2),
    faceClippedUnitary (H := joint Y ℕ) (amplify ℕ (B n)) (faceClippedAmplify_selfAdjoint (Y := Y) (B n) (hB n))
      (Real.pi / 2), ?_, ?_⟩
  · exact faceClippedUnitary_intertwines (H := Y) (K := joint Y ℕ)
      (B n) (amplify ℕ (B n)) (hB n)
      (faceClippedAmplify_selfAdjoint (Y := Y) (B n) (hB n)) (faceAuxiliaryWriter J A₀)
      (faceClippedGenerator_writer J A₀ terms left right coeff (Nat.cast_nonneg n) hWriter) _
  · rwa [facePassivePath_quarterTurn] at hn

end QG.Scalar.Laboratory
