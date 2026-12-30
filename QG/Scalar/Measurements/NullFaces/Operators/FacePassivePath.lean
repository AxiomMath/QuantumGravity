import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedSwap

/-! The exact passive rotation through any angle on the two copies of the selected modes. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

def facePassiveLeft (θ : ℝ) (c d : s → ℂ) : s → ℂ :=
  fun i => (Real.cos θ : ℂ) * c i - (Real.sin θ : ℂ) * d i

def facePassiveRight (θ : ℝ) (c d : s → ℂ) : s → ℂ :=
  fun i => (Real.sin θ : ℂ) * c i + (Real.cos θ : ℂ) * d i

private theorem facePassive_cos_sin (θ : ℝ) :
    (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq θ

private theorem facePassive_left_inv (θ : ℝ) (c d : s → ℂ) :
    facePassiveLeft θ (facePassiveLeft (-θ) c d) (facePassiveRight (-θ) c d) = c := by
  funext i
  simp only [facePassiveLeft, facePassiveRight, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
  linear_combination c i * facePassive_cos_sin θ

private theorem facePassive_right_inv (θ : ℝ) (c d : s → ℂ) :
    facePassiveRight θ (facePassiveLeft (-θ) c d) (facePassiveRight (-θ) c d) = d := by
  funext i
  simp only [facePassiveLeft, facePassiveRight, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
  linear_combination d i * facePassive_cos_sin θ

private theorem facePassive_inner (θ : ℝ) (a b c d : s → ℂ) :
    (∑ i, conj (facePassiveLeft θ a b i) * facePassiveLeft θ c d i) +
      (∑ i, conj (facePassiveRight θ a b i) * facePassiveRight θ c d i) =
    (∑ i, conj (a i) * c i) + ∑ i, conj (b i) * d i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [facePassiveLeft, facePassiveRight, map_mul, map_sub, map_add, Complex.conj_ofReal]
  linear_combination (conj (a i) * c i + conj (b i) * d i) * facePassive_cos_sin θ

open private faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

private theorem faceAllVectors_total (K : Hilbert) : Total (fun v : K.E => v) := by
  rw [totalSpan, Set.range_id', Submodule.span_univ]
  exact dense_univ

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

private def facePassiveTriple
    (p : ((s → ℂ) × (faceRemainderFock F u s).E) × (s → ℂ)) : Y.E :=
  J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s p.1.1) p.1.2)
    (faceSelectedExp F u s p.2)

private theorem facePassiveTriple_total : Total (facePassiveTriple F hu hOrtho J) := by
  let D := faceSelectedSplit (s := s) F hu hOrtho
  let f : (s → ℂ) × (faceRemainderFock F u s).E → H.E :=
    fun p => D.pair (faceSelectedExp F u s p.1) p.2
  have hf : Total f :=
    faceSwap_pairTotal D (u := faceSelectedExp F u s) (v := fun v => v)
      (faceSelectedExp_total F u s) (faceAllVectors_total (faceRemainderFock F u s))
  exact faceSwap_pairTotal J (u := f) (v := faceSelectedExp F u s) hf (faceSelectedExp_total F u s)

private theorem facePassiveTriple_inner
    (a b c d : s → ℂ) (r q : (faceRemainderFock F u s).E) :
    ⟪facePassiveTriple F hu hOrtho J ((a,r),b),
      facePassiveTriple F hu hOrtho J ((c,q),d)⟫_ℂ =
      Complex.exp ((∑ i, conj (a i) * c i) + ∑ i, conj (b i) * d i) * ⟪r,q⟫_ℂ := by
  simp only [facePassiveTriple, J.inner, (faceSelectedSplit (s := s) F hu hOrtho).inner,
    faceSelectedExp_inner F hu hOrtho]
  rw [mul_right_comm, ← Complex.exp_add]

private theorem facePassivePath_exists (θ : ℝ) :
    ∃ U : Unitary Y Y, ∀ (a b : s → ℂ) (r : (faceRemainderFock F u s).E),
      U (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s a) r)
        (faceSelectedExp F u s b)) =
      J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair
        (faceSelectedExp F u s (facePassiveLeft θ a b)) r)
        (faceSelectedExp F u s (facePassiveRight θ a b)) := by
  let X := ((s → ℂ) × (faceRemainderFock F u s).E) × (s → ℂ)
  let f : X → Y.E := facePassiveTriple F hu hOrtho J
  let rotate (q : ℝ) (p : X) : X :=
    ((facePassiveLeft q p.1.1 p.2, p.1.2), facePassiveRight q p.1.1 p.2)
  let g (p : X) : Y.E := f (rotate θ p)
  have hf : Total f := facePassiveTriple_total F hu hOrtho J
  have hRange : Set.range g = Set.range f := by
    ext v
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨rotate θ p,rfl⟩
    · rintro ⟨⟨⟨a,r⟩,b⟩,rfl⟩
      refine ⟨rotate (-θ) ((a,r),b), ?_⟩
      change f ((facePassiveLeft θ (facePassiveLeft (-θ) a b) (facePassiveRight (-θ) a b), r),
        facePassiveRight θ (facePassiveLeft (-θ) a b) (facePassiveRight (-θ) a b)) = f ((a,r),b)
      rw [facePassive_left_inv, facePassive_right_inv]
  have hg : Total g := (totalSpan _).mpr (hRange ▸ (totalSpan _).mp hf)
  have hGram : Matrix.gram ℂ f = Matrix.gram ℂ g := by
    ext ⟨⟨a,r⟩,b⟩ ⟨⟨c,q⟩,d⟩
    change ⟪facePassiveTriple F hu hOrtho J ((a,r),b),
      facePassiveTriple F hu hOrtho J ((c,q),d)⟫_ℂ =
      ⟪facePassiveTriple F hu hOrtho J ((facePassiveLeft θ a b,r),facePassiveRight θ a b),
        facePassiveTriple F hu hOrtho J ((facePassiveLeft θ c d,q),facePassiveRight θ c d)⟫_ℂ
    rw [facePassiveTriple_inner, facePassiveTriple_inner, facePassive_inner]
  obtain ⟨U,hU⟩ := totalEquiv hf hg hGram
  exact ⟨U, fun a b r => hU ((a,r),b)⟩

/-- Rotate corresponding selected modes, with the remainder of the original
Fock space unchanged. -/
def facePassivePath (θ : ℝ) : Unitary Y Y :=
  (facePassivePath_exists F hu hOrtho J θ).choose

theorem facePassivePath_pair (θ : ℝ) (a b : s → ℂ) (r : (faceRemainderFock F u s).E) :
    facePassivePath F hu hOrtho J θ
      (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s a) r)
        (faceSelectedExp F u s b)) =
    J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair
      (faceSelectedExp F u s (facePassiveLeft θ a b)) r)
      (faceSelectedExp F u s (facePassiveRight θ a b)) :=
  (facePassivePath_exists F hu hOrtho J θ).choose_spec a b r

theorem facePassivePath_quarterTurn :
    facePassivePath F hu hOrtho J (Real.pi / 2) = facePassiveUnusedSwap F hu hOrtho J := by
  apply unitaryOnTotal (facePassiveTriple_total F hu hOrtho J)
  rintro ⟨⟨a,r⟩,b⟩
  change facePassivePath F hu hOrtho J (Real.pi / 2)
    (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s a) r)
      (faceSelectedExp F u s b)) =
    facePassiveUnusedSwap F hu hOrtho J
      (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s a) r)
        (faceSelectedExp F u s b))
  have hLeft : facePassiveLeft (Real.pi / 2) a b = -b := by
    funext i
    simp [facePassiveLeft, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hRight : facePassiveRight (Real.pi / 2) a b = a := by
    funext i
    simp [facePassiveRight, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [facePassivePath_pair, facePassiveUnusedSwap_pair, faceSelectedParity_coherent, hLeft, hRight]

end QG.Scalar.Laboratory
