import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter

/-! Transfer from a precut writer comparison and commuting clipped swaps
to occupation of unused modes in the original column. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration

variable {H K : Hilbert}

private theorem faceProj_pythagoras (P : Op K) (hP : IsStarProjection P) (z : K.E) :
    ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 := by
  have hPP : P (P z) = P z := DFunLike.congr_fun hP.isIdempotentElem.eq z
  have hO : ⟪P z, z - P z⟫_ℂ = 0 := by
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_right P z (P z), hP.isSelfAdjoint.adjoint_eq,
      hPP, sub_self]
  simpa only [add_sub_cancel, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P z) (z - P z) hO

private theorem face_op_le_of_contraction {A : Between H K} (hA : ‖A‖ ≤ 1) (z : H.E) :
    ‖A z‖ ≤ ‖z‖ :=
  (A.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

/-- Recover the full comparison from the retained column. The uncut
comparison vector may be subnormalized, as for a finite writer column. -/
theorem facePrecut_full_norm (P : Op K) (hP : IsStarProjection P) (v a : K.E)
    {t d : ℝ} (hv : ‖v‖ = 1) (ha : ‖a‖ ≤ 1) (ht : ‖v - P v‖ ≤ t)
    (hd : ‖P a - P v‖ ≤ d) :
    ‖a - v‖ ≤ d + t + Real.sqrt (t ^ 2 + 2 * d) := by
  have hpv : ‖P v‖ ≤ 1 := (face_op_le_of_contraction (hP.norm_le _) v).trans_eq hv
  have hpa : ‖P a‖ ≤ 1 := (face_op_le_of_contraction (hP.norm_le _) a).trans ha
  have ht₀ := (norm_nonneg _).trans ht
  have hd₀ := (norm_nonneg _).trans hd
  have hDiff : ‖P v‖ - ‖P a‖ ≤ d := by
    have h := norm_sub_le_norm_sub_add_norm_sub (P v) (P a) (0 : K.E)
    simp only [sub_zero, show ‖P v - P a‖ = ‖P a - P v‖ from norm_sub_rev _ _] at h
    linarith
  have hSqDiff : ‖P v‖ ^ 2 - ‖P a‖ ^ 2 ≤ 2 * d := by
    calc
      _ = (‖P v‖ - ‖P a‖) * (‖P v‖ + ‖P a‖) := by ring
      _ ≤ d * (‖P v‖ + ‖P a‖) :=
        mul_le_mul_of_nonneg_right hDiff (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ 2 * d := by
        simpa [mul_comm, one_add_one_eq_two] using
          mul_le_mul_of_nonneg_left (add_le_add hpv hpa) hd₀
  have hV := faceProj_pythagoras P hP v
  have hA := faceProj_pythagoras P hP a
  have hTail : ‖a - P a‖ ≤ Real.sqrt (t ^ 2 + 2 * d) := by
    apply Real.le_sqrt_of_sq_le
    have hvT := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have ha₂ := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [hv] at hV
    linarith
  calc
    ‖a - v‖ ≤ ‖a - P a‖ + ‖P a - v‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ ‖a - P a‖ + (‖P a - P v‖ + ‖P v - v‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub ..)
    _ ≤ _ := by rw [norm_sub_rev (P v) v]; linarith

/-- The precut bound on the same physical and modified writer columns,
with energy projections on both sides. -/
def FaceWriterPrecut (P : Op H) (Q : Op K) (A₁ A₀ : Between H K) (ε : ℝ) : Prop :=
  ‖Q.comp ((A₁ - A₀).comp P)‖ ≤ ε * ‖A₁‖

theorem facePrecut_retained_error (P : Op H) (Q : Op K) (hQ : IsStarProjection Q)
    (A₁ A₀ : Between H K) (o : H.E) (v : K.E) {δ ε : ℝ} (hε : 0 ≤ ε)
    (ho : ‖o‖ = 1) (hPo : P o = o) (hA₁ : ‖A₁‖ ≤ 1) (hClose : ‖A₁ o - v‖ ≤ δ)
    (hPrecut : FaceWriterPrecut P Q A₁ A₀ ε) :
    ‖Q (A₀ o) - Q v‖ ≤ δ + ε := by
  let B := Q.comp ((A₁ - A₀).comp P)
  have hCut : ‖Q (A₁ o) - Q (A₀ o)‖ ≤ ε := by
    have hB : ‖B‖ ≤ ε := hPrecut.trans (mul_le_of_le_one_right hε hA₁)
    have h := (B.le_opNorm o).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg o))
    simpa only [B, ContinuousLinearMap.comp_apply, sub_apply, hPo,
      map_sub, ho, mul_one] using h
  have h1 : ‖Q (A₁ o) - Q v‖ ≤ δ := by
    rw [← map_sub]
    exact (face_op_le_of_contraction (hQ.norm_le _) _).trans hClose
  exact (norm_sub_le_norm_sub_add_norm_sub (Q (A₀ o)) (Q (A₁ o)) (Q v)).trans
    (by rw [norm_sub_rev (Q (A₀ o))]; linarith)

/-- The swap graph estimates on the retained original column and on
the bare vacuum. The inputs refer to the exact swap and to one bounded
clipped comparison at a common clipping height. -/
def FaceSwapGraphBound {G L : Hilbert} (S S' : Unitary G G) (U U' : Unitary L L)
    (o : G.E) (z : L.E) (e : ℝ) : Prop :=
  ‖S' o - S o‖ ≤ e ∧ ‖U' z - U z‖ ≤ e

/-- One unused family, together with its fresh auxiliary vacuum.
The occupation identity is an exact intertwining for the projection of
the auxiliary onto its nonvacuum sector. -/
structure FaceUnusedModeComparison (A₀ : Between H K) (o : H.E)
    (z : K.E) (N : Op K) (γ : ℝ) where
  InputAux : Hilbert
  OutputAux : Hilbert
  input : Iso H InputAux
  output : Iso K OutputAux
  extendedWriter : Between InputAux OutputAux
  extendedContractive : ‖extendedWriter‖ ≤ 1
  extendedOnVacuum : ∀ x, extendedWriter (input x) = output (A₀ x)
  inputSwap : Unitary InputAux InputAux
  outputSwap : Unitary OutputAux OutputAux
  inputVacuumFixed : inputSwap (input o) = input o
  auxiliaryNonvacuum : Op OutputAux
  auxiliaryContractive : ‖auxiliaryNonvacuum‖ ≤ 1
  auxiliaryInitiallyVacuum : ∀ v, auxiliaryNonvacuum (output v) = 0
  occupationTransfer : ∀ v, auxiliaryNonvacuum (outputSwap (output v)) = outputSwap (output (N v))
  clipped : ∀ κ > 0, ∃ (S' : Unitary InputAux InputAux) (U' : Unitary OutputAux OutputAux),
    (∀ x, U' (extendedWriter x) = extendedWriter (S' x)) ∧
    FaceSwapGraphBound inputSwap S' outputSwap U' (input o) (output z) (γ + κ)

/-- The norm bound after the two graph comparisons and the two
uncut-column comparisons. -/
def faceUnusedDisplacementBound (t d γ : ℝ) : ℝ :=
  2 * t + 2 * (d + t + Real.sqrt (t ^ 2 + 2 * d)) + 2 * γ

/-- Move a bounded clipped swap past the finite modified writer, then
remove the clipping loss. All errors are measured on the original
column or on the bare auxiliary vacuum. -/
theorem faceUnusedMode_displacement {A₀ : Between H K} {o : H.E} {z v : K.E}
    {N : Op K} {t e γ : ℝ} (D : FaceUnusedModeComparison A₀ o z N γ)
    (ht : ‖v - z‖ ≤ t) (he : ‖A₀ o - v‖ ≤ e) :
    ‖D.outputSwap (D.output v) - D.output v‖ ≤ 2 * t + 2 * e + 2 * γ := by
  apply le_of_forall_pos_le_add
  intro κ hκ
  obtain ⟨S', U', hComm, hGraph⟩ := D.clipped (κ / 2) (by positivity)
  have hGraphInput := hGraph.1
  have hGraphOutput := hGraph.2
  rw [D.inputVacuumFixed] at hGraphInput
  have hCompare (U : Unitary D.OutputAux D.OutputAux) (x y : K.E) :
      ‖U (D.output x) - U (D.output y)‖ = ‖x - y‖ := by
    rw [← map_sub, U.norm_map, ← map_sub, D.output.norm_map]
  have hOut (x y : K.E) : ‖D.output x - D.output y‖ = ‖x - y‖ := by
    rw [← map_sub, D.output.norm_map]
  have hTail : ‖D.outputSwap (D.output v) - U' (D.output v)‖ ≤ 2 * t + (γ + κ / 2) := by
    calc
      _ ≤ ‖D.outputSwap (D.output v) - D.outputSwap (D.output z)‖ +
          (‖D.outputSwap (D.output z) - U' (D.output z)‖ +
            ‖U' (D.output z) - U' (D.output v)‖) :=
        (norm_sub_le_norm_sub_add_norm_sub ..).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub ..))
      _ ≤ _ := by
        rw [hCompare, hCompare, norm_sub_rev (z : K.E), norm_sub_rev (D.outputSwap (D.output z))]
        linarith
  have hSmall : ‖U' (D.output (A₀ o)) - D.output (A₀ o)‖ ≤ γ + κ / 2 := by
    rw [← D.extendedOnVacuum, hComm, ← map_sub]
    exact (face_op_le_of_contraction D.extendedContractive _).trans hGraphInput
  have hFull : ‖U' (D.output v) - D.output v‖ ≤ 2 * e + (γ + κ / 2) := by
    calc
      _ ≤ ‖U' (D.output v) - U' (D.output (A₀ o))‖ +
          (‖U' (D.output (A₀ o)) - D.output (A₀ o)‖ +
            ‖D.output (A₀ o) - D.output v‖) :=
        (norm_sub_le_norm_sub_add_norm_sub ..).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub ..))
      _ ≤ _ := by rw [hCompare, hOut, norm_sub_rev v (A₀ o)]; linarith
  calc
    ‖D.outputSwap (D.output v) - D.output v‖ ≤
        ‖D.outputSwap (D.output v) - U' (D.output v)‖ + ‖U' (D.output v) - D.output v‖ :=
      norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by linarith

/-- Exact transfer into the nonvacuum auxiliary sector bounds the system
occupation amplitude by the displacement of the original column. -/
theorem faceUnusedMode_norm {A₀ : Between H K} {o : H.E} {z v : K.E}
    {N : Op K} {t e γ : ℝ} (D : FaceUnusedModeComparison A₀ o z N γ)
    (ht : ‖v - z‖ ≤ t) (he : ‖A₀ o - v‖ ≤ e) :
    ‖N v‖ ≤ 2 * t + 2 * e + 2 * γ := by
  have hTransfer :
      ‖N v‖ = ‖D.auxiliaryNonvacuum (D.outputSwap (D.output v) - D.output v)‖ := by
    rw [map_sub, D.occupationTransfer, D.auxiliaryInitiallyVacuum, sub_zero,
      D.outputSwap.norm_map, D.output.norm_map]
  rw [hTransfer]
  exact (face_op_le_of_contraction D.auxiliaryContractive _).trans
    (faceUnusedMode_displacement D ht he)

/-- The precut estimate and the clipped-swap hypotheses bound occupation
on the original normalized column. -/
theorem faceUnusedMode_mass (P : Op H) (Q : Op K) (hQ : IsStarProjection Q)
    (A₁ A₀ : Between H K) (o : H.E) (v : K.E) (N : Op K) {t δ ε γ : ℝ}
    (hε : 0 ≤ ε) (ho : ‖o‖ = 1) (hv : ‖v‖ = 1) (hPo : P o = o)
    (hA₁ : ‖A₁‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) (ht : ‖v - Q v‖ ≤ t)
    (hClose : ‖A₁ o - v‖ ≤ δ) (hPrecut : FaceWriterPrecut P Q A₁ A₀ ε)
    (D : FaceUnusedModeComparison A₀ o (Q v) N γ) :
    ‖N v‖ ^ 2 ≤ (faceUnusedDisplacementBound t (δ + ε) γ) ^ 2 := by
  have hEnergy := facePrecut_retained_error P Q hQ A₁ A₀ o v hε ho hPo hA₁ hClose hPrecut
  have hA : ‖A₀ o‖ ≤ 1 := (face_op_le_of_contraction hA₀ o).trans_eq ho
  have hRest := facePrecut_full_norm Q hQ v (A₀ o) hv hA ht hEnergy
  exact pow_le_pow_left₀ (norm_nonneg _) (faceUnusedMode_norm D ht hRest) 2

private theorem faceUnused_amplified_projection (P : Op H) (hP : IsStarProjection P) :
    IsStarProjection (amplify ℕ P : Op (joint H ℕ)) := by
  constructor
  · change amplify ℕ P * amplify ℕ P = amplify ℕ P
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext j
    exact DFunLike.congr_fun hP.isIdempotentElem.eq (v j)
  · change (amplify ℕ P).adjoint = amplify ℕ P
    apply operatorDiag (H := joint H ℕ)
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, ← (lp.hasSum_inner (𝕜 := ℂ) v
      (amplify ℕ P v)).tsum_eq, ← (lp.hasSum_inner (𝕜 := ℂ) (amplify ℕ P v) v).tsum_eq]
    exact tsum_congr fun j => by
      simp only [amplifyApply, ← ContinuousLinearMap.adjoint_inner_right,
        hP.isSelfAdjoint.adjoint_eq]

private theorem faceUnused_vacuum_in_cut {c : Constants} (x : Realized c)
    {R : ℝ} (hR : 0 ≤ R) : x.F.energy.P (Set.Iic R) x.o = x.o := by
  have hVac : x.F.energy.P {0} x.o = x.o := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact projectGround _ _ (QG.Boson.vacuum_energy x.F)
  have hSub : ({0} : Set ℝ) ⊆ Set.Iic R := by simpa using hR
  have hI := x.F.energy.inter (Set.Iic R) {0} measurableSet_Iic (measurableSet_singleton _)
  rw [Set.inter_eq_right.mpr hSub] at hI
  have h := DFunLike.congr_fun hI x.o
  change x.F.energy.P {0} x.o = x.F.energy.P (Set.Iic R) (x.F.energy.P {0} x.o) at h
  simpa only [hVac] using h.symm

private theorem faceUnused_amplified_mass (ρ : State H) (A : Op H) :
    promisedStockEnergy ρ A = ‖amplify ℕ A (faceDensityVector ρ)‖ ^ 2 :=
  (idleSquare (amplify ℕ A (faceDensityVector ρ))).tsum_eq

private theorem faceUnused_density_norm (ρ : State H) : ‖faceDensityVector ρ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [(idleSquare (faceDensityVector ρ)).unique ρ.trace_one, one_pow]

private theorem faceUnused_vacuum_norm {c : Constants} (x : Realized c) : ‖x.o‖ = 1 := by
  have h := congrArg Complex.re x.D.S.normalized
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
  nlinarith [norm_nonneg x.o]

private theorem faceUnusedMode_spectral (A : Spectrum H) (o : H.E) (ho : ‖o‖ = 1)
    (ρ : State H) (N : Op H) (hN : IsStarProjection N)
    {R E δ ε γ : ℝ} (hR : 0 < R) (hE : MeanBound ρ A E) (hε : 0 ≤ ε)
    (hPo : A.P (Set.Iic R) o = o) (A₁ A₀ : Between H (joint H ℕ))
    (hA₁ : ‖A₁‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) (hClose : ‖A₁ o - faceDensityVector ρ‖ ≤ δ)
    (hPrecut : FaceWriterPrecut (H := H) (K := joint H ℕ)
      (A.P (Set.Iic R)) (amplify ℕ (A.P (Set.Iic R))) A₁ A₀ ε)
    (hSwap : FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ o
      (amplify ℕ (A.P (Set.Iic R)) (faceDensityVector ρ)) (amplify ℕ N) γ) :
    (ρ.read N).re ≤ (faceUnusedDisplacementBound (Real.sqrt (E / R)) (δ + ε) γ) ^ 2 := by
  let P : Op H := A.P (Set.Iic R)
  let Q : Op (joint H ℕ) := amplify ℕ P
  let v : (joint H ℕ).E := faceDensityVector ρ
  have hP : IsStarProjection P := by
    refine ⟨?_, A.symm _ measurableSet_Iic⟩
    change P * P = P
    simpa only [P, Set.inter_self] using
      (A.inter (Set.Iic R) (Set.Iic R) measurableSet_Iic measurableSet_Iic).symm
  have hQ := faceUnused_amplified_projection P hP
  have hSub : ‖v - Q v‖ ^ 2 = promisedStockEnergy ρ (1 - P) := by
    rw [faceUnused_amplified_mass ρ]
    congr 2
  have ht : ‖v - Q v‖ ≤ Real.sqrt (E / R) := by
    apply Real.le_sqrt_of_sq_le
    rw [hSub]
    exact faceEnergyCut_complement_mass A ρ hR hE
  have hRead : promisedStockEnergy ρ N = (ρ.read N).re := by
    rw [promisedStockEnergy_eq_read, hN.isSelfAdjoint.adjoint_eq]
    change (ρ.read (N * N)).re = _
    rw [hN.isIdempotentElem.eq]
  rw [← hRead, faceUnused_amplified_mass]
  exact faceUnusedMode_mass (H := H) (K := joint H ℕ) P Q hQ A₁ A₀ o v
    (amplify ℕ N) hε ho (faceUnused_density_norm ρ) hPo hA₁ hA₀ ht hClose hPrecut hSwap

open QG.Canonical.Null

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
  {H₀ : QG.ScalarModel.Null.Harmonics} {positive : Bool}

/-- The unused-mode occupation probability in the original incident state.
The energy-tail term is from the free spectral measure of that state. -/
theorem faceUnusedMode_canonical (ρ : State x.H) (N : Op x.H) (hN : IsStarProjection N)
    {R E δ ε γ : ℝ} (hR : 0 < R) (hE : MeanBound ρ x.F.energy E) (hε : 0 ≤ ε)
    (A₁ A₀ : Between x.H (joint x.H ℕ)) (hA₁ : ‖A₁‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1)
    (hClose : ‖A₁ x.o - faceDensityVector ρ‖ ≤ δ)
    (hPrecut : FaceWriterPrecut (H := x.H) (K := joint x.H ℕ) (x.F.energy.P (Set.Iic R))
      (amplify ℕ (x.F.energy.P (Set.Iic R))) A₁ A₀ ε)
    (hSwap : FaceUnusedModeComparison (H := x.H) (K := joint x.H ℕ) A₀ x.o
      (amplify ℕ (x.F.energy.P (Set.Iic R)) (faceDensityVector ρ)) (amplify ℕ N) γ) :
    (ρ.read N).re ≤ (faceUnusedDisplacementBound (Real.sqrt (E / R)) (δ + ε) γ) ^ 2 :=
  faceUnusedMode_spectral (H := x.H) x.F.energy x.o (faceUnused_vacuum_norm x) ρ N hN
    hR hE hε (faceUnused_vacuum_in_cut x hR.le) A₁ A₀ hA₁ hA₀ hClose hPrecut hSwap

/-- The comparison bound holds eventually in the scaling parameter, uniformly
over all promised states and all finite unused families indexed by `ι`.
The same finite writer pair is chosen before the family. -/
theorem facePromise_unusedMode (w : Field x) (J : Inverse H₀ D positive C) (W : ℝ)
    {ι : Type*} (occupation : ι → Op x.H) (hProjection : ∀ F, IsStarProjection (occupation F))
    {R δ ε γ : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hSupply : ∀ᶠ L : ℝ in atTop, ∀ (ρ : State x.H) (V : Between x.H (joint x.H ℕ)),
      ρ ∈ Promise w J L W → ‖V‖ ≤ 1 → V x.o = faceDensityVector ρ →
      (∀ j, faceWriterEntry V j ∈ whole w J L) →
      ∃ A₁ A₀ : Between x.H (joint x.H ℕ), ‖A₁‖ ≤ 1 ∧ ‖A₀‖ ≤ 1 ∧
        ‖A₁ x.o - V x.o‖ ≤ δ ∧
        FaceWriterPrecut (H := x.H) (K := joint x.H ℕ)
          (x.F.energy.P (Set.Iic R)) (amplify ℕ (x.F.energy.P (Set.Iic R))) A₁ A₀ ε ∧
        ∀ F : ι, Nonempty (FaceUnusedModeComparison (H := x.H) (K := joint x.H ℕ) A₀ x.o
          (amplify ℕ (x.F.energy.P (Set.Iic R)) (V x.o)) (amplify ℕ (occupation F)) γ)) :
    ∀ᶠ L : ℝ in atTop, ∀ ρ ∈ Promise w J L W, ∀ F : ι,
      (ρ.read (occupation F)).re ≤
        (faceUnusedDisplacementBound (Real.sqrt ((c.hbar * W / b) / R)) (δ + ε) γ) ^ 2 := by
  filter_upwards [hSupply] with L hL ρ hρ F
  obtain ⟨V, hV, hVec, hMem⟩ := facePromise_writer w J hρ
  obtain ⟨A₁, A₀, hA₁, hA₀, hClose, hPrecut, hSwap⟩ := hL ρ V hρ hV hVec hMem
  rw [hVec] at hClose hSwap
  obtain ⟨swap⟩ := hSwap F
  exact faceUnusedMode_canonical (x := x) ρ (occupation F) (hProjection F) hR hρ.1 hε
    A₁ A₀ hA₁ hA₀ hClose hPrecut swap

end QG.Scalar.Laboratory
