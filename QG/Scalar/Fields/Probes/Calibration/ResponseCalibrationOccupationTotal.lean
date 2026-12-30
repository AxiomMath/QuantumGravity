import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPhysicalSpan

/-! Exact total-count transport between two occupations of the same spectator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator QG.Scalar.Microscopic

open private boundedAdd from QG.Spectral.Continuous
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countMiddleEmbedding countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private remainderCoherent remainderCoherent_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickBand_phase_remainder from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

variable {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

theorem responseCalibration_countNumberSector_univ (m : ℕ) :
    countNumberSector S m =
      ((relativeEntry_countBandNumber Set.univ MeasurableSet.univ).spectral S).P {(m : ℝ)} := by
  ext v
  apply S.ext
  intro n
  let A := relativeEntry_countBandNumber (Set.univ : Set Space3) MeasurableSet.univ
  filter_upwards [ShellObservable.number.spectral_event S {(m : ℝ)} (measurableSet_singleton _) n v,
    A.spectral_event S {(m : ℝ)} (measurableSet_singleton _) n v] with k h₁ h₂
  change S.wave n (((ShellObservable.number.spectral S).P {(m : ℝ)}) v) k =
    S.wave n (((A.spectral S).P {(m : ℝ)}) v) k
  rw [h₁, h₂]
  simp [A, relativeEntry_countBandNumber, ShellObservable.number]

private theorem totalBand_phase_pair_shift (a b : Occupation d) (k : ℕ) (hk : level b = level a + k)
    (t : ℝ) (u : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    let N := (relativeEntry_countBandNumber Set.univ MeasurableSet.univ).spectral S
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    ⟪V b u, N.bounded (wave t) (V b u)⟫_ℂ = wave t k * ⟪V a u, N.bounded (wave t) (V a u)⟫_ℂ := by
  intro N V
  let T := relativeEntry_wickOccupationColumns S e he ho
  let U (o : Occupation d) := (countMiddleEmbedding T o).adjoint.comp
    ((N.bounded (wave t)).comp (countMiddleEmbedding T o))
  have hU : U b = wave t k • U a := by
    apply onTotal (remainderCoherent_total e S)
    intro r
    let hs : ∀ i, ∀ᵐ p ∂volume, p ∉ (Set.univ : Set Space3) → e i p = 0 :=
      fun _ => ae_of_all _ fun _ hp => (hp (Set.mem_univ _)).elim
    let rp := wickBand_phase_remainder e MeasurableSet.univ hs t r
    let w : T.rem.E := remainderCoherent e S r
    let w' : T.rem.E := remainderCoherent e S rp
    have h (o : Occupation d) : U o w = wave t (level o) • w' := by
      change (countMiddleEmbedding T o).adjoint (N.bounded (wave t) (T.V o w)) = _
      have hph : N.bounded (wave t) (T.V o w) = wave t (level o) • T.V o w' :=
        relativeEntry_wickOccupation_band_phase S e he ho MeasurableSet.univ hs t o r
      rw [hph, map_smul, countMiddleEmbedding_adjoint T o o w', ite_eq_left rfl]
    change U b w = wave t k • U a w
    rw [h b, h a, smul_smul, hk, Nat.cast_add, add_comm (level a : ℝ)]
    congr 1
    simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]
  change ⟪countMiddleEmbedding T b u, N.bounded (wave t) (countMiddleEmbedding T b u)⟫_ℂ =
    wave t k * ⟪countMiddleEmbedding T a u, N.bounded (wave t) (countMiddleEmbedding T a u)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right]
  change ⟪u, U b u⟫_ℂ = _ * ⟪u, U a u⟫_ℂ
  rw [hU, smul_apply, inner_smul_right]

/-- Dropping selected occupation steps from a fixed total sector shifts
the total count by their exact number on the same spectator. -/
theorem responseCalibration_occupation_total_lower
    (a b : Occupation d) (m k : ℕ) (hk : level b = level a + k)
    (u : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (hu : countNumberSector S (m+k) ((relativeEntry_wickOccupationColumns S e he ho).V b u) =
      (relativeEntry_wickOccupationColumns S e he ho).V b u) :
    countNumberSector S m ((relativeEntry_wickOccupationColumns S e he ho).V a u) =
      (relativeEntry_wickOccupationColumns S e he ho).V a u := by
  rw [responseCalibration_countNumberSector_univ] at hu ⊢
  let N := (relativeEntry_countBandNumber Set.univ MeasurableSet.univ).spectral S
  let V := (relativeEntry_wickOccupationColumns S e he ho).V
  let f (x : ℝ) := (k : ℝ) + x
  have hf : Measurable f := measurable_const.add measurable_id
  let A : Set ℝ := {(m : ℝ)}
  let B : Set ℝ := {((m+k : ℕ) : ℝ)}
  have hA : MeasurableSet A := measurableSet_singleton _
  have hB : MeasurableSet B := measurableSet_singleton _
  have hpre : f ⁻¹' Bᶜ = Aᶜ := by
    ext x
    simp only [f, A, B, mem_preimage, mem_compl_iff, mem_singleton_iff, Nat.cast_add, not_iff_not]
    constructor <;> intro h <;> linarith
  have hLaw : N.law (V b u) = (N.law (V a u)).map f := by
    have : IsFiniteMeasure (N.law (V a u)) := N.finite _
    have : IsFiniteMeasure (N.law (V b u)) := N.finite _
    apply waveDetermines
    intro t
    rw [← boundedDiag N (waveBB t), integral_map hf.aemeasurable (waveBB t).1.aestronglyMeasurable]
    have h (x : ℝ) : wave t (f x) = wave t k * wave t x := by
      simp only [f, wave, mul_add, Complex.ofReal_add, Complex.exp_add]
    simp_rw [h]
    rw [integral_const_mul, ← boundedDiag N (waveBB t)]
    exact totalBand_phase_pair_shift S e he ho a b k hk t u
  have hB₀ : N.P Bᶜ (V b u) = 0 := by
    calc
      _ = (N.P Bᶜ * N.P B) (V b u) := by
        change N.P Bᶜ (V b u) = N.P Bᶜ (N.P B (V b u))
        rw [hu]
      _ = N.P ∅ (V b u) := by rw [← N.inter _ _ hB.compl hB, compl_inter_self]
      _ = 0 := (lawZero N MeasurableSet.empty _).mp measure_empty
  have hBμ := (lawZero N hB.compl _).mpr hB₀
  rw [hLaw, Measure.map_apply hf hB.compl, hpre] at hBμ
  have hA₀ := (lawZero N hA.compl _).mp hBμ
  have hadd : ind A + ind Aᶜ = (1 : ℝ → ℂ) := by
    funext x
    by_cases hx : x ∈ A <;> simp [ind, hx]
  have hsum : N.P A (V a u) + N.P Aᶜ (V a u) = V a u := by
    rw [← boundedInd N hA, ← boundedInd N hA.compl, ← boundedAdd _ (indBB hA) (indBB hA.compl),
      hadd, boundedOne]
  rwa [hA₀, add_zero] at hsum


/-- Extracting a total count from one occupation column changes only
its common spectator vector. -/
theorem responseCalibration_countNumberSector_column (m : ℕ) (a : Occupation d)
    (u : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    let V := countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a
    countNumberSector S m (V u) = V (V.adjoint (countNumberSector S m (V u))) := by
  intro V
  let T := relativeEntry_wickOccupationColumns S e he ho
  let P := countNumberSector S m
  let B := V.comp V.adjoint
  have hIn : ∀ i : Fin d, (true : Bool) = true → ∀ᵐ p ∂volume, p ∉ (Set.univ : Set Space3) → e i p = 0 :=
    fun _ _ => ae_of_all _ fun _ hp => (hp (Set.mem_univ _)).elim
  have hOut : ∀ i : Fin d, (true : Bool) = false → ∀ᵐ p ∂volume, p ∈ (Set.univ : Set Space3) → e i p = 0 :=
    fun _ h => nomatch h
  have hcomm : B.comp P = P.comp B := by
    dsimp only [P]
    rw [responseCalibration_countNumberSector_univ]
    exact responseCalibration_mixed_count_column_event S e he ho MeasurableSet.univ
      (fun _ => true) hIn hOut a (A := {(m : ℝ)}) (measurableSet_singleton _)
  have hB : B (V u) = V u := by
    change V (V.adjoint (T.V a u)) = V u
    rw [countMiddleEmbedding_adjoint T a a u, ite_eq_left rfl]
  have h := DFunLike.congr_fun hcomm (V u)
  change B (P (V u)) = P (B (V u)) at h
  rw [hB] at h
  exact h.symm

end QG.Scalar.Fields
