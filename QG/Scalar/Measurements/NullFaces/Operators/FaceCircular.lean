import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut

/-! A fixed complex unitary diagonalizes both selected slots of the passive path. -/

noncomputable section
open Filter
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

open private facePassiveTriple facePassiveTriple_total facePassiveTriple_inner
  from QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath
open private faceCoherent_total faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private faceStepEnergy_splitPhase from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

private def faceCircularScale : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

private theorem faceCircularScale_sq : faceCircularScale ^ 2 = 1 / 2 := by
  have h : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold faceCircularScale
  rw [← Complex.ofReal_pow, h, Complex.ofReal_div]
  norm_num

private theorem faceCircularScale_conj : conj faceCircularScale = faceCircularScale := by
  exact Complex.conj_ofReal _

private def faceCircularPlus (a b : s → ℂ) : s → ℂ :=
  fun i => faceCircularScale * (a i + Complex.I * b i)

private def faceCircularMinus (a b : s → ℂ) : s → ℂ :=
  fun i => faceCircularScale * (a i - Complex.I * b i)

private theorem faceCircular_inner (a b c d : s → ℂ) :
    (∑ i, conj (faceCircularPlus a b i) * faceCircularPlus c d i) +
      (∑ i, conj (faceCircularMinus a b i) * faceCircularMinus c d i) =
    (∑ i, conj (a i) * c i) + ∑ i, conj (b i) * d i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [faceCircularPlus, faceCircularMinus, map_mul, map_add, map_sub,
    faceCircularScale_conj, Complex.conj_I]
  calc
    _ = (2 * faceCircularScale ^ 2) *
        (conj (a i) * c i - Complex.I ^ 2 * (conj (b i) * d i)) := by ring
    _ = _ := by rw [faceCircularScale_sq, Complex.I_sq]; ring

private theorem faceCircular_surj (a b : s → ℂ) :
    ∃ c d, faceCircularPlus c d = a ∧ faceCircularMinus c d = b := by
  refine ⟨fun i => faceCircularScale * (a i + b i),
    fun i => -Complex.I * faceCircularScale * (a i - b i), ?_, ?_⟩
  · funext i
    calc
      faceCircularPlus _ _ i = faceCircularScale ^ 2 *
          ((a i + b i) - Complex.I ^ 2 * (a i - b i)) := by
            unfold faceCircularPlus
            ring
      _ = a i := by rw [faceCircularScale_sq, Complex.I_sq]; ring
  · funext i
    calc
      faceCircularMinus _ _ i = faceCircularScale ^ 2 *
          ((a i + b i) + Complex.I ^ 2 * (a i - b i)) := by
            unfold faceCircularMinus
            ring
      _ = b i := by rw [faceCircularScale_sq, Complex.I_sq]; ring

private theorem faceCircular_wave (θ x : ℝ) :
    wave θ x = (Real.cos (θ * x) : ℂ) + (Real.sin (θ * x) : ℂ) * Complex.I := by
  rw [wave, mul_comm, Complex.exp_mul_I]
  simp

private theorem faceCircularPlus_passive (θ : ℝ) (a b : s → ℂ) :
    faceCircularPlus (facePassiveLeft θ a b) (facePassiveRight θ a b) =
      faceStepCoordinates (fun _ => 1) θ (faceCircularPlus a b) := by
  funext i
  simp only [faceCircularPlus, facePassiveLeft, facePassiveRight, faceStepCoordinates,
    faceCircular_wave, mul_one]
  linear_combination -(faceCircularScale * Real.sin θ * b i) * Complex.I_sq

private theorem faceCircularMinus_passive (θ : ℝ) (a b : s → ℂ) :
    faceCircularMinus (facePassiveLeft θ a b) (facePassiveRight θ a b) =
      faceStepCoordinates (fun _ => -1) θ (faceCircularMinus a b) := by
  funext i
  simp only [faceCircularMinus, facePassiveLeft, facePassiveRight, faceStepCoordinates,
    faceCircular_wave, mul_neg, mul_one, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  linear_combination -(faceCircularScale * Real.sin θ * b i) * Complex.I_sq

private theorem faceCircularPlus_step (t : ℝ) (a b : s → ℂ) :
    faceCircularPlus (faceStepCoordinates w t a) (faceStepCoordinates w t b) =
      faceStepCoordinates w t (faceCircularPlus a b) := by
  funext i
  simp only [faceCircularPlus, faceStepCoordinates]
  ring

private theorem faceCircularMinus_step (t : ℝ) (a b : s → ℂ) :
    faceCircularMinus (faceStepCoordinates w t a) (faceStepCoordinates w t b) =
      faceStepCoordinates w t (faceCircularMinus a b) := by
  funext i
  simp only [faceCircularMinus, faceStepCoordinates]
  ring

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

private theorem faceCircular_exists :
    ∃ V : Unitary Y Y, ∀ a b r,
      V (facePassiveTriple F hu hOrtho J ((a,r),b)) =
        facePassiveTriple F hu hOrtho J ((faceCircularPlus a b,r),faceCircularMinus a b) := by
  let X := ((s → ℂ) × (faceRemainderFock F u s).E) × (s → ℂ)
  let f : X → Y.E := facePassiveTriple F hu hOrtho J
  let g (p : X) := f ((faceCircularPlus p.1.1 p.2, p.1.2), faceCircularMinus p.1.1 p.2)
  have hf := facePassiveTriple_total F hu hOrtho J
  have hRange : Set.range g = Set.range f := by
    ext v
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨⟨⟨a,r⟩,b⟩,rfl⟩
      obtain ⟨c,d,hc,hd⟩ := faceCircular_surj a b
      exact ⟨((c,r),d), by change f ((faceCircularPlus c d,r),faceCircularMinus c d) = _; rw [hc,hd]⟩
  have hg : Total g := (totalSpan _).mpr (hRange ▸ (totalSpan _).mp hf)
  have hGram : Matrix.gram ℂ f = Matrix.gram ℂ g := by
    ext ⟨⟨a,r⟩,b⟩ ⟨⟨c,q⟩,d⟩
    change ⟪facePassiveTriple F hu hOrtho J ((a,r),b),
      facePassiveTriple F hu hOrtho J ((c,q),d)⟫_ℂ =
      ⟪facePassiveTriple F hu hOrtho J ((faceCircularPlus a b,r),faceCircularMinus a b),
        facePassiveTriple F hu hOrtho J ((faceCircularPlus c d,q),faceCircularMinus c d)⟫_ℂ
    rw [facePassiveTriple_inner, facePassiveTriple_inner, faceCircular_inner]
  obtain ⟨V,hV⟩ := totalEquiv hf hg hGram
  exact ⟨V, fun a b r => hV ((a,r),b)⟩

def faceCircular : Unitary Y Y := (faceCircular_exists F hu hOrtho J).choose

private theorem faceCircular_triple (a b : s → ℂ) (r : (faceRemainderFock F u s).E) :
    faceCircular F hu hOrtho J (facePassiveTriple F hu hOrtho J ((a,r),b)) =
      facePassiveTriple F hu hOrtho J ((faceCircularPlus a b,r),faceCircularMinus a b) :=
  (faceCircular_exists F hu hOrtho J).choose_spec a b r

theorem faceCircular_passive (N : Spectrum Y)
    (hN : ∀ t a b r, N.bounded (wave t) (facePassiveTriple F hu hOrtho J ((a,r),b)) =
      facePassiveTriple F hu hOrtho J
        ((faceStepCoordinates (fun _ => 1) t a,r),faceStepCoordinates (fun _ => -1) t b))
    (t : ℝ) (v : Y.E) :
    faceCircular F hu hOrtho J (facePassivePath F hu hOrtho J t v) =
      N.bounded (wave t) (faceCircular F hu hOrtho J v) := by
  let V := (faceCircular F hu hOrtho J).toLinearIsometry.toContinuousLinearMap
  let U := (facePassivePath F hu hOrtho J t).toLinearIsometry.toContinuousLinearMap
  have h : V.comp U = (N.bounded (wave t)).comp V := by
    apply onTotal (facePassiveTriple_total F hu hOrtho J)
    rintro ⟨⟨a,r⟩,b⟩
    change faceCircular F hu hOrtho J (facePassivePath F hu hOrtho J t
      (facePassiveTriple F hu hOrtho J ((a,r),b))) = _
    have hP : facePassivePath F hu hOrtho J t (facePassiveTriple F hu hOrtho J ((a,r),b)) =
        facePassiveTriple F hu hOrtho J ((facePassiveLeft t a b,r),facePassiveRight t a b) :=
      facePassivePath_pair F hu hOrtho J t a b r
    rw [hP, faceCircular_triple, faceCircularPlus_passive, faceCircularMinus_passive]
    change _ = N.bounded (wave t) (faceCircular F hu hOrtho J
      (facePassiveTriple F hu hOrtho J ((a,r),b)))
    rw [faceCircular_triple, hN]
  exact DFunLike.congr_fun h v

theorem faceCircular_energy (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂MeasureTheory.volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y)
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    (hC : ∀ t v a, C.bounded (wave t) (J.pair v a) =
      J.pair ((faceStepEnergy F he).bounded (wave t) v) (B.bounded (wave t) a))
    (E : Set ℝ) (hE : MeasurableSet E) (v : Y.E) :
    C.P E (faceCircular F hu hOrtho J v) = faceCircular F hu hOrtho J (C.P E v) := by
  apply faceEnergy_commute_of_character C (faceCircular F hu hOrtho J) _ hE v
  intro t
  let V := (faceCircular F hu hOrtho J).toLinearIsometry.toContinuousLinearMap
  let A := C.bounded (wave t)
  let T := faceSelectedSplit (s := s) F hu hOrtho
  have hTotal := faceSwap_pairTotal J (faceSwap_pairTotal T (faceSelectedExp_total F u s)
    (show Total (faceRemainderExp F u s) from faceCoherent_total _)) (faceSelectedExp_total F u s)
  have hComm : A.comp V = V.comp A := by
    apply onTotal hTotal
    rintro ⟨⟨a,g⟩,b⟩
    have hAct (c d : s → ℂ) :
        C.bounded (wave t) (facePassiveTriple F hu hOrtho J ((c,faceRemainderExp F u s g),d)) =
          facePassiveTriple F hu hOrtho J
            ((faceStepCoordinates w t c,faceRemainderExp F u s
              ⟨faceStepPhase e t ((g : Amp) - faceFamilyAmplitude u s g),
                faceStepPhase_valid he t (amplitude_sub g.2 (faceFamilyAmplitude_valid hu s g))⟩),
              faceStepCoordinates w t d) := by
      unfold facePassiveTriple
      rw [hC, hB, faceStepEnergy_splitPhase F hu hOrtho he hSupport]
    change C.bounded (wave t) (faceCircular F hu hOrtho J
      (facePassiveTriple F hu hOrtho J ((a,faceRemainderExp F u s g),b))) =
      faceCircular F hu hOrtho J (C.bounded (wave t)
        (facePassiveTriple F hu hOrtho J ((a,faceRemainderExp F u s g),b)))
    rw [faceCircular_triple, hAct, hAct, faceCircular_triple,
      faceCircularPlus_step, faceCircularMinus_step]
  exact fun x => DFunLike.congr_fun hComm x

end QG.Scalar.Laboratory
