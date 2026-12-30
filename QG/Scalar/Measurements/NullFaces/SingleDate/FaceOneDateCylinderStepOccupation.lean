import QG.Scalar.Laboratory.Resets.CylinderRemoval
import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy

/-! Ordinary occupation vectors have the corresponding physical additive
energy when their one-body white modes each lie in a single step. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Oscillator QG.Boson QG.Boson.Removal QG.Spectral QG.Recognition QG.Approximation

open private occupationGrid lowerSector lowerSector_coeff from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private fock_number_diagonal from QG.Scalar.Laboratory.Resets.CylinderNumberTransport
open private cylinderRemoval_bounded from QG.Scalar.Laboratory.Resets.CylinderRemoval

variable {n : ℕ} {H : Hilbert} {hbar : ℝ}

/-- The additive value on the ordinary multi-index, including every
coordinate of its finite section. -/
def oneDateSectionStepValue (w : Fin n → ℝ) (m : Occupation n) : ℝ :=
  ∑ i, w i * (m i : ℝ)

private theorem stepValue_add (w : Fin n → ℝ) (m : Occupation n) (i : Fin n) :
    oneDateSectionStepValue w (m + step i) = oneDateSectionStepValue w m + w i := by
  simp only [oneDateSectionStepValue, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [step_ne hj]

private theorem sectionLower_basis (k : ℕ) (i : Fin n) (m : Occupation n)
    (hm : level m = k+1) :
    lowerSector k i (occupationGrid n m) =
      (Real.sqrt (m i : ℝ) : ℂ) • occupationGrid n (m - step i) := by
  apply (occupationGrid n).repr.injective
  apply Subtype.ext
  funext q
  simp only [HilbertBasis.repr_apply_apply, lowerSector_coeff, inner_smul_right]
  by_cases hi : m i = 0
  · have hne : q + step i ≠ m := by
      intro h
      have h' := congrFun h i
      simp [hi] at h'
    simp [hi, (occupationGrid n).orthonormal.2 hne]
  · have hsub : m - step i + step i = m :=
      tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))
    have hq : level (m - step i) = k := by
      have h := congrArg Oscillator.level hsub
      rw [level_add_step, hm] at h
      omega
    by_cases he : q = m - step i
    · subst q
      have hi' : m i - 1 + 1 = m i := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
      have hi'' : ((m i - 1 : ℕ) : ℝ) + 1 = (m i : ℝ) := by exact_mod_cast hi'
      simp [hq, hsub, hi'', (occupationGrid n).orthonormal.1,
        inner_self_eq_norm_sq_to_K]
    · have hne : q + step i ≠ m := fun h => he ((add_left_injective (step i)) (h.trans hsub.symm))
      simp [(occupationGrid n).orthonormal.2 he, (occupationGrid n).orthonormal.2 hne]

private theorem sectionOther_wave_zero (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (m : Occupation n) {k : ℕ} (hk : k ≠ level m) :
    S.wave k (cylinderVacuumEmbedding S b n (occupationGrid n m)) =ᵐ[volume] 0 := by
  let v := cylinderVacuumEmbedding S b n (occupationGrid n m)
  let E : Set ℝ := {(level m : ℝ)}
  have hE : MeasurableSet E := measurableSet_singleton _
  have hP : (S.fock hbar).number.P E v = v := by
    simpa [E, v, occupationGrid] using (fock_number_diagonal (n := n) S b hbar E hE m)
  have hh := ShellObservable.number.spectral_event S E hE k v
  change ∀ᵐ x ∂volume, S.wave k ((S.fock hbar).number.P E v) x =
    if (k : ℝ) ∈ E then S.wave k v x else 0 at hh
  have hne : (k : ℝ) ≠ (level m : ℝ) := by exact_mod_cast hk
  rw [hP] at hh
  exact hh.mono fun x hx => by simpa [E, hne] using hx

private theorem sectorJoin_value (e : Space3 → ℝ) (he : Measurable e)
    {k : ℕ} (p : Modes 1 × Modes k) :
    (faceStepEnergyShell e he).value (1+k) (Removal.join p.1 p.2).1 =
      e (p.1.1 0) + (faceStepEnergyShell e he).value k p.2.1 := by
  simp only [faceStepEnergyShell, Removal.join, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Fin.sum_univ_one]

/-- The wave vanishes off the exact shell energy dictated by its
multi-index. Its support proof uses the bounded physical removal row. -/
theorem oneDateSection_stepWaveSupport (S : Sectors H) (b : WhiteBasis)
    {e : Space3 → ℝ} (he : Measurable e) (w : Fin n → ℝ)
    (hSupport : ∀ i : Fin n, ∀ᵐ x ∂volume, e x ≠ w i → configuration (b i) x = 0)
    (k : ℕ) (m : Occupation n) (hm : level m = k) :
    ∀ᵐ x : Shell k ∂volume, (faceStepEnergyShell e he).value k x ≠ oneDateSectionStepValue w m →
      S.wave k (cylinderVacuumEmbedding S b n (occupationGrid n m)) x = 0 := by
  induction k generalizing m with
  | zero =>
    have hm' := level_eq_zero hm
    subst m
    exact Eventually.of_forall (fun x hx => False.elim (hx (by simp [faceStepEnergyShell, oneDateSectionStepValue])))
  | succ k ih =>
    let v := cylinderVacuumEmbedding S b n (occupationGrid n m)
    have hrow (i : Fin n) : ∀ᵐ x : Shell k ∂volume,
        w i + (faceStepEnergyShell e he).value k x ≠ oneDateSectionStepValue w m →
          S.wave k (cylinderVacuumEmbedding S b n (Complex.I • lowerSector k i (occupationGrid n m))) x = 0 := by
      rw [sectionLower_basis k i m hm, smul_smul]
      let C := Complex.I * (Real.sqrt (m i : ℝ) : ℂ)
      change ∀ᵐ x ∂volume, w i + (faceStepEnergyShell e he).value k x ≠
        oneDateSectionStepValue w m → S.wave k (cylinderVacuumEmbedding S b n
          (C • (show Osc n from occupationGrid n (m - step i)))) x = 0
      rw [(cylinderVacuumEmbedding S b n).map_smul]
      by_cases hi : 0 < m i
      · have hs : m - step i + step i = m := tsub_add_cancel_of_le (step_le hi)
        have hlev : level (m - step i) = k := by
          have h := congrArg Oscillator.level hs
          rw [level_add_step, hm] at h
          omega
        have hvalue : oneDateSectionStepValue w m = w i + oneDateSectionStepValue w (m - step i) := by
          exact ((congrArg (oneDateSectionStepValue w) hs).symm.trans
            (stepValue_add w (m - step i) i)).trans (add_comm _ _)
        filter_upwards [ih (m - step i) hlev, S.wave_smul k
          (Complex.I * (Real.sqrt (m i : ℝ) : ℂ)) (cylinderVacuumEmbedding S b n
            (occupationGrid n (m - step i)))] with x hx hsmul hMismatch
        rw [hsmul]
        change C • S.wave k (cylinderVacuumEmbedding S b n (occupationGrid n (m - step i))) x = 0
        rw [hx (fun h => hMismatch ((congrArg (w i + ·) h).trans hvalue.symm)), smul_zero]
      · have hz : m i = 0 := by omega
        simp only [C, hz, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_smul]
        exact (QG.Scalar.Fields.wave_zero S k).mono fun _ h _ => h
    have hLift (i : Fin n) : ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k),
        (e (p.1.1 0) ≠ w i → modeProd (configuration (b i)) p.1 = 0) ∧
        (w i + (faceStepEnergyShell e he).value k p.2.1 ≠ oneDateSectionStepValue w m →
          S.wave k (cylinderVacuumEmbedding S b n (Complex.I • lowerSector k i (occupationGrid n m)))
            p.2.1 p.2.2 = 0) := by
      have hf : ∀ᵐ x : Shell 1 ∂volume, e (x 0) ≠ w i → configuration (b i) (x 0) = 0 :=
        (volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.ae (hSupport i)
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := dm 1) (ν := dm k)).ae
        ((Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins 1)))).ae hf)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := dm 1) (ν := dm k)).ae
        ((Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins k)))).ae (hrow i))
      filter_upwards [h1, h2] with p ha hb
      exact ⟨fun he => by simp [modeProd, ha he], fun he => congrFun (hb he) p.2.2⟩
    have hAll := ae_all_iff.mpr hLift
    have hRemove := cylinderRemoval_bounded S b 1 k (occupationGrid n m)
    have hJoined : ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k),
        (faceStepEnergyShell e he).value (1+k) (Removal.join p.1 p.2).1 ≠ oneDateSectionStepValue w m →
          S.wave (1+k) v (Removal.join p.1 p.2).1 (Removal.join p.1 p.2).2 = 0 := by
      filter_upwards [hRemove, hAll] with p hp hAll hMismatch
      rw [sectorJoin_value] at hMismatch
      have hZ : raw (S.wave (1+k) v) p.1 p.2 = 0 := by
        rw [hp]
        apply Finset.sum_eq_zero
        intro i _
        by_cases heq : e (p.1.1 0) = w i
        · rw [(hAll i).2 (by simpa only [heq] using hMismatch), mul_zero]
        · rw [(hAll i).1 heq, zero_mul]
      have hn : (Real.sqrt (((1+k).factorial : ℝ) / k.factorial) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_ne_zero'.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_pos.mpr (Nat.factorial_pos _))))
      exact (mul_eq_zero.mp hZ).resolve_left hn
    let J := joinEquiv 1 k
    have hJ : MeasurePreserving J ((dm 1).prod (dm k)) (dm (1+k)) := by
      change MeasurePreserving (joinEquiv 1 k) _ _
      rw [show ⇑(joinEquiv 1 k) = Function.uncurry (@Removal.join 1 k) from funext joinEquiv_apply]
      exact join_preserving 1 k
    have hAllModes : ∀ᵐ p : Modes (1+k) ∂dm (1+k),
        (faceStepEnergyShell e he).value (1+k) p.1 ≠ oneDateSectionStepValue w m →
          S.wave (1+k) v p.1 p.2 = 0 := by
      simpa only [← joinEquiv_apply, ← show ⇑J = ⇑(joinEquiv 1 k) from rfl,
        MeasurableEquiv.apply_symm_apply] using (hJ.symm J).quasiMeasurePreserving.ae hJoined
    have hShell : ∀ᵐ x : Shell (1+k) ∂volume, (faceStepEnergyShell e he).value (1+k) x ≠
        oneDateSectionStepValue w m → S.wave (1+k) v x = 0 :=
      (Measure.ae_ae_of_ae_prod hAllModes).mono fun x hx hMismatch =>
        funext fun s => (Measure.ae_count_iff.mp hx) s hMismatch
    let P := fun j => ∀ᵐ x : Shell j ∂volume,
      (faceStepEnergyShell e he).value j x ≠ oneDateSectionStepValue w m → S.wave j v x = 0
    exact (congrArg P (Nat.add_comm 1 k)).mp hShell

/-- Every finite ordinary Hermite occupation diagonalizes the original
physical additive step spectrum at the exact multi-index energy. -/
theorem oneDateSection_stepDiagonal (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    {e : Space3 → ℝ} (he : Measurable e) (w : Fin n → ℝ)
    (hSupport : ∀ i : Fin n, ∀ᵐ x ∂volume, e x ≠ w i → configuration (b i) x = 0) :
    Diagonal (faceStepEnergy (S.fock hbar) he)
      (fun m => cylinderVacuumEmbedding S b n (occupationGrid n m)) (oneDateSectionStepValue w) := by
  classical
  intro s hs m
  let v := cylinderVacuumEmbedding S b n (occupationGrid n m)
  let A := faceStepEnergyShell e he
  let B := faceStepEnergy (S.fock hbar) he
  have hSpectral : B = A.spectral S := rfl
  rw [show faceStepEnergy (S.fock hbar) he = A.spectral S from hSpectral]
  apply S.ext
  intro k
  have hP := A.spectral_event S s hs k v
  have hZ := QG.Scalar.Fields.wave_zero S k
  by_cases hk : k = level m
  · subst k
    have hSupport' := oneDateSection_stepWaveSupport S b he w hSupport (level m) m rfl
    filter_upwards [hP, hZ, hSupport'] with x hx hz hv
    change S.wave (level m) ((A.spectral S).P s v) x =
      S.wave (level m) (if oneDateSectionStepValue w m ∈ s then v else 0) x
    rw [hx]
    by_cases heq : A.value (level m) x = oneDateSectionStepValue w m
    · rw [heq]
      split <;> simp_all
    · have hzero : S.wave (level m) v x = 0 := hv heq
      rw [hzero]
      by_cases hm : oneDateSectionStepValue w m ∈ s <;> simp [hm, hzero, hz]
  · filter_upwards [hP, hZ, sectionOther_wave_zero S b hbar m hk] with x hx hz hv
    change S.wave k ((A.spectral S).P s v) x =
      S.wave k (if oneDateSectionStepValue w m ∈ s then v else 0) x
    have hzero : S.wave k v x = 0 := hv
    rw [hx, hzero]
    by_cases hm : oneDateSectionStepValue w m ∈ s <;> simp [hm, hzero, hz]

end QG.Scalar.Laboratory
