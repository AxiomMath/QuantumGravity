import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReliableRead

/-! Mixing the exact native encoder with the original zero-price blank. -/

noncomputable section

open scoped Classical ComplexOrder InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition QG.Scalar.Records
open ReferenceCompression
open private finiteNormalMixture normalPull_positive rareAverage_mean from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness

variable {H K : Hilbert} {n : ℕ}

private def encoderWeights (q : ℝ) : Fin 2 → ℝ := ![q, 1 - q]

private theorem encoderWeights_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ encoderWeights q i := by
  fin_cases i
  · exact hq.1
  · exact sub_nonneg.mpr hq.2

private theorem encoderWeights_sum (q : ℝ) : ∑ i, encoderWeights q i = 1 := by
  simp [encoderWeights, Fin.sum_univ_two]

/-- The two original physical branches are combined as a normal channel
on the same infinite output space. -/
def oneDateEncoderMix (C : Channel H K) (blank : State K)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : Channel H K where
  pull := (q : ℂ) • C.pull + ((1 - q : ℝ) : ℂ) • (prepare H blank).pull
  cp n T h := by
    intro v
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hq.1) (C.cp n T h v))
      (mul_nonneg (by exact_mod_cast sub_nonneg.mpr hq.2) ((prepare H blank).cp n T h v))
  normal ρ := by
    let a : Fin 2 → State K := ![pushed C ρ, blank]
    obtain ⟨ω, hω⟩ := finiteNormalMixture a (encoderWeights q) (encoderWeights_nonneg hq)
      (encoderWeights_sum q)
    refine ⟨ω.vec, ω.trace_one.summable, ω.trace_one.tsum_eq.le, fun B => ?_⟩
    change ρ.read ((q : ℂ) • C.pull B + ((1 - q : ℝ) : ℂ) • (prepare H blank).pull B) = ω.read B
    rw [hω.2.2, readAdd, readScale, readScale,
      show ρ.read ((prepare H blank).pull B) = blank.read B by
        change ρ.read (blank.read B • (1 : Op H)) = _
        rw [readScale, readOne, mul_one]]
    simp only [Fin.sum_univ_two, encoderWeights, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [pushed_reduced C ρ B]
  total := by
    change (q : ℂ) • C.pull 1 + ((1 - q : ℝ) : ℂ) • (prepare H blank).pull 1 = _
    rw [C.total, (prepare H blank).total, ← add_smul, ← Complex.ofReal_add, add_sub_cancel,
      Complex.ofReal_one, one_smul]

private theorem encoderMix_read (C : Channel H K) (blank : State K)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (ρ : State H) (B : Op K) :
    (pushed (oneDateEncoderMix C blank q hq) ρ).read B =
      (q : ℂ) * (pushed C ρ).read B + ((1 - q : ℝ) : ℂ) * blank.read B := by
  rw [pushed_reduced]
  change ρ.read ((q : ℂ) • C.pull B + ((1 - q : ℝ) : ℂ) • (blank.read B • (1 : Op H))) = _
  rw [readAdd, readScale, readScale, readScale, readOne, mul_one, pushed_reduced C ρ B]

private def registerIdentity (n : ℕ) : Channel (Dits n) (Dits n) :=
  inclusionChannel (LinearIsometry.id : Iso (Dits n) (Dits n))

private theorem registerIdentity_pull (T : Op (Dits n)) : (registerIdentity n).pull T = T := by
  simp only [registerIdentity, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  apply operatorDiag
  intro x
  exact sandwichEntry (H := Dits n) (K := Dits n) _ _ _ _

private theorem mixedRecovery_completeError (A B I : Channel H K)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ T, A.pull T = (q : ℂ) • I.pull T + ((1 - q : ℝ) : ℂ) • B.pull T) :
    completeError A I Set.univ ≤ 2 * (1 - q) := by
  apply Real.sSup_le _ (by linarith [hq.2])
  rintro _ ⟨R, hR, ρ, _, _, _, σ, ω, hσ, hω, rfl⟩
  let : Countable R := hR
  obtain ⟨τ,hτ,_⟩ := extendedState B ρ
  let a : Fin 2 → State (joint K R) := ![ω, τ]
  obtain ⟨ζ, hζ⟩ := finiteNormalMixture a (encoderWeights q) (encoderWeights_nonneg hq)
    (encoderWeights_sum q)
  have hRead (T : Op (joint K R)) :
      ζ.read T = (q : ℂ) * ω.read T + ((1 - q : ℝ) : ℂ) * τ.read T := by
    rw [hζ.2.2]
    simp [encoderWeights, a, Fin.sum_univ_two]
  have hEqual : ∀ T, σ.read T = ζ.read T := sameReadings.mp fun i j T => by
    rw [hσ, hA, ← readBlock ζ, hRead, readBlock, readBlock, hω, hτ, ← readBlock, ← readBlock, ← readBlock]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    rw [readAdd (H := joint H R), readScale (V := Idle H R), readScale (V := Idle H R)]
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ ω))
  rintro _ ⟨T, _, hT, rfl⟩
  rw [hEqual, hRead, show (q : ℂ) * ω.read T + ((1 - q : ℝ) : ℂ) * τ.read T - ω.read T =
    ((1 - q : ℝ) : ℂ) * (τ.read T - ω.read T) by push_cast; ring,
    norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hq.2), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le_of_le ((readBound τ T).trans hT) ((readBound ω T).trans hT)).trans_eq (by norm_num))
    (sub_nonneg.mpr hq.2)

/-- The same accessible decoder gives the canonical reliable channel,
charging error two only at the original failure weight. -/
theorem oneDateEncoderMix_reliable {M : Algebra H} (C : Channel (Dits n) H)
    (D : Channel H (Dits n)) (hD : Accessible M D.pull)
    (hExact : ∀ T, C.pull (D.pull T) = T) (blank : State H)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) (qu : Bool) :
    reliable (oneDateEncoderMix C blank q hq).pull M qu (2 * (1 - q)) := by
  let E := oneDateEncoderMix C blank q hq
  let I := registerIdentity n
  have hC (T : Op (Dits n)) : (postChannel E D).pull T =
      (q : ℂ) • I.pull T + ((1 - q : ℝ) : ℂ) • (postChannel (prepare (Dits n) blank) D).pull T := by
    change (q : ℂ) • C.pull (D.pull T) + ((1 - q : ℝ) : ℂ) • (prepare (Dits n) blank).pull (D.pull T) = _
    rw [hExact, show I.pull T = T from registerIdentity_pull T, postChannel_pull]
  have hErr : ErrorLE (E.pull ∘ D.pull) (identityOp (Dits n)) (2 * (1 - q)) :=
    ⟨postChannel E D, I, fun T => ⟨rfl,(registerIdentity_pull T).symm⟩,
      mixedRecovery_completeError _ _ _ hq hC⟩
  have hChan : IsChannel E.pull := ⟨E, fun _ => rfl⟩
  refine ⟨hChan, ?_⟩
  cases qu
  · obtain ⟨L, hSucc⟩ := oneDateReliable_basisMeasurement E hn (qu := true)
      (show reliable E.pull M true (2 * (1 - q)) from ⟨hChan,hChan,D,hD,hErr⟩)
    refine ⟨(∑ j, probability (stateAt j) (E.pull (L.effect j))) / n, ?_, L, rfl⟩
    have hs (i : Fin n) : probability (pushed E (stateAt i)) (L.effect i) =
        probability (stateAt i) (E.pull (L.effect i)) :=
      congrArg Complex.re (pushed_reduced E (stateAt i) (L.effect i))
    simp_rw [hs] at hSucc
    exact hSucc
  · exact ⟨hChan,D,hD,hErr⟩

/-- An exact alphabet with an all-input price bound yields the original
reliable paid test, still with an all-input price bound after mixing. -/
theorem oneDateEncoderMix_paid {c : Constants} (x : Realized c)
    {M : Algebra x.H} (C : Channel (Dits n) x.H) (D : Channel x.H (Dits n))
    (hD : Accessible M D.pull) (hExact : ∀ T, C.pull (D.pull T) = T)
    (blank : State x.H) (hZero : MeanBound blank x.D.energy 0)
    {U m ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hn : 0 < n)
    (hInput : ∀ ρ : State (Dits n), MeanBound (pushed C ρ) x.D.energy U)
    (hBudget : (1 - ε / 2) * U ≤ m * c.mass) (qu every : Bool) :
    paid x M qu every m ε (Real.log n) := by
  let q := 1 - ε / 2
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [q]; linarith [hε.2], by dsimp [q]; linarith [hε.1]⟩
  let E := oneDateEncoderMix C blank q hq
  refine ⟨n, hn, rfl, E, ?_, fun ρ _ => ⟨pushed E ρ, pushed_reduced E ρ, ?_⟩⟩
  · have he : 2 * (1 - q) = ε := by dsimp [q]; ring
    rw [← he]
    exact oneDateEncoderMix_reliable C D hD hExact blank hq hn qu
  · have h := rareAverage_mean x.D.energy blank (pushed C ρ) (pushed E ρ) hq hZero (hInput ρ)
      (fun B => (encoderMix_read C blank hq ρ B).trans (add_comm ..))
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal hBudget), h.2.trans hBudget⟩

/-- A finite occupation row of an included factor has an exact encoder
and accessible recovery on its entire span. The price is evaluated on
the same blank-prepared encoder before the two branches are mixed. -/
theorem oneDateEncoderMix_paid_of_nativeSplit {c : Constants} (x : Realized c)
    {M : Algebra x.H} {A K : Hilbert} (J : Split A K x.H) (bath : State K)
    (hM : Set.range J.left.pull ⊆ M) (V : Iso (Dits n) A)
    (labelBlank : State (Dits n)) (vacuum : State x.H)
    (hZero : MeanBound vacuum x.D.energy 0)
    {U m ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hn : 0 < n)
    (hInput : ∀ ρ : State (Dits n),
      MeanBound (pushed (process (partialExpectation J bath) V) ρ) x.D.energy U)
    (hBudget : (1 - ε / 2) * U ≤ m * c.mass) (qu every : Bool) :
    paid x M qu every m ε (Real.log n) := by
  let C := process (partialExpectation J bath) V
  let D := postChannel J.left (inverseChannel V labelBlank)
  have hD : Accessible M D.pull := fun T => hM ⟨(inverseChannel V labelBlank).pull T, rfl⟩
  have hExact (T : Op (Dits n)) : C.pull (D.pull T) = T := by
    let S := (inverseChannel V labelBlank).pull T
    have h := (blankFresh J bath).2 S 1
    rw [J.right.total, mul_one, readOne (H := K), one_smul] at h
    change sandwich V.toContinuousLinearMap ((partialExpectation J bath).pull (J.left.pull S)) = T
    rw [h]
    exact inverseChannel_left V labelBlank T
  exact oneDateEncoderMix_paid x C D hD hExact vacuum hZero hε hn hInput hBudget qu every

end QG.Scalar.Laboratory
