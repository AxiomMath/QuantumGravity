import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedWaves
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The exact Fock factor of the selected modes, with its complementary factor. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Records

variable {H K L : Hilbert} {hbar : ℝ} {ι : Type}

private def faceCoherentSpace {I : Type} (g : I → H.E) : Submodule ℂ H.E :=
  (Submodule.span ℂ (Set.range g)).topologicalClosure

private instance {I : Type} (g : I → H.E) : CompleteSpace (faceCoherentSpace g) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private abbrev faceCoherentHilbert {I : Type} (g : I → H.E) : Hilbert where
  E := faceCoherentSpace g
  complete := inferInstance

private def faceCoherentVector {I : Type} (g : I → H.E) (i : I) :
    (faceCoherentHilbert g).E :=
  ⟨g i, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩

private theorem faceCoherent_total {I : Type} (g : I → H.E) :
    Total (faceCoherentVector g) := by
  rw [totalSpan]
  intro v
  rw [closure_subtype]
  change (v : H.E) ∈ closure (((faceCoherentSpace g).subtype) ''
    (Submodule.span ℂ (Set.range (faceCoherentVector g)) : Set (faceCoherentSpace g)))
  rw [← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
  exact v.2

/-- The coherent closure for the finite selected oscillator modes. -/
abbrev faceSelectedFock (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) : Hilbert :=
  faceCoherentHilbert (fun c : s → ℂ => F.expVec (faceModeWave u s c))

def faceSelectedExp (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) (c : s → ℂ) :
    (faceSelectedFock F u s).E :=
  faceCoherentVector (fun c : s → ℂ => F.expVec (faceModeWave u s c)) c

theorem faceSelectedExp_total (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) :
    Total (faceSelectedExp F u s) :=
  faceCoherent_total _

theorem faceSelectedExp_inner (F : Fock H hbar) {u : ι → Amp} {s : Finset ι}
    (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (c d : s → ℂ) :
    ⟪faceSelectedExp F u s c, faceSelectedExp F u s d⟫_ℂ =
      Complex.exp (∑ i, conj (c i) * d i) := by
  change ⟪F.expVec (faceModeWave u s c), F.expVec (faceModeWave u s d)⟫_ℂ = _
  rw [faceFock_exp_pair F (faceModeWave_valid hu c) (faceModeWave_valid hu d),
    ← ampLp_inner (faceModeWave_valid hu c) (faceModeWave_valid hu d)]
  congr 1
  conv_lhs => rw [show faceModeWave u s c = ∑ i : s, c i • u i from rfl,
      faceAmpLp_sum _ (fun i : s => amplitude_smul _ (hu i)), sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [ampLp_smul _ (hu i), inner_smul_left, ampLp_inner (hu i) (faceModeWave_valid hu d),
    faceModeWave_coord hu hOrtho d i]

/-- The coherent closure for the complementary one-body waves. -/
abbrev faceRemainderFock (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) : Hilbert :=
  faceCoherentHilbert (fun f : {f : Amp // Amplitude f} =>
    F.expVec ((f : Amp) - faceFamilyAmplitude u s f))

def faceRemainderExp (F : Fock H hbar) (u : ι → Amp) (s : Finset ι)
    (f : {f : Amp // Amplitude f}) : (faceRemainderFock F u s).E :=
  faceCoherentVector (fun f : {f : Amp // Amplitude f} =>
    F.expVec ((f : Amp) - faceFamilyAmplitude u s f)) f

theorem faceFock_coherent_total (F : Fock H hbar) :
    Total (fun f : {f : Amp // Amplitude f} => F.expVec f) := by
  rw [totalSpan]
  apply F.total.mono
  apply Submodule.span_mono
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

private theorem faceSwap_map_mem_of_total {I : Type} {u : I → H.E}
    (hu : Total u) (T : Between H K) (S : Submodule ℂ K.E)
    (hS : IsClosed (S : Set K.E)) (h : ∀ i, T (u i) ∈ S) (x : H.E) : T x ∈ S := by
  have hSpan : Submodule.span ℂ (Set.range u) ≤ S.comap T.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact closure_minimal hSpan (hS.preimage T.continuous) ((totalSpan _).mp hu x)

private theorem faceSwap_pairTotal {I J : Type} (D : Split H K L)
    {u : I → H.E} {v : J → K.E} (hu : Total u) (hv : Total v) :
    Total (fun p : I × J => D.pair (u p.1) (v p.2)) := by
  rw [totalSpan]
  let S := Submodule.span ℂ (Set.range fun p : I × J => D.pair (u p.1) (v p.2))
  have hs : Submodule.span ℂ {w | ∃ x y, w = D.pair x y} ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    refine faceSwap_map_mem_of_total hv (pairWith (swapLegs D) x) S.topologicalClosure
      S.isClosed_topologicalClosure (fun j => ?_) y
    exact faceSwap_map_mem_of_total hu (pairWith D (v j)) S.topologicalClosure
      S.isClosed_topologicalClosure (fun i =>
        S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (i,j)))) x
  intro z
  exact closure_minimal hs S.isClosed_topologicalClosure (D.full z)

variable (F : Fock H hbar) {u : ι → Amp} (s : Finset ι)
  (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

include hu hOrtho in
private theorem faceSelected_reconstruct (c : s → ℂ) {g : Amp} (hg : Amplitude g) :
    let f := faceModeWave u s c + (g - faceFamilyAmplitude u s g)
    (∀ i : s, pairAmp (u i) f = c i) ∧
    f - faceFamilyAmplitude u s f = g - faceFamilyAmplitude u s g := by
  let r := g - faceFamilyAmplitude u s g
  have hR : Amplitude r := amplitude_sub hg (faceFamilyAmplitude_valid hu s g)
  have hP : faceFamilyAmplitude u s r = 0 :=
    faceFamilyAmplitude_zero_of_orthogonal (faceFamilyAmplitude_remainder_orthogonal hu hOrtho hg)
  constructor
  · intro i
    rw [pair_add_right (faceModeWave_valid hu c) hR (hu i), faceModeWave_coord hu hOrtho,
      faceFamilyAmplitude_remainder_orthogonal hu hOrtho hg i i.2, add_zero]
  · change faceModeWave u s c + r - faceFamilyAmplitude u s (faceModeWave u s c + r) = r
    rw [faceFamilyAmplitude_add hu (faceModeWave_valid hu c) hR,
      faceModeWave_self hu hOrtho, hP, add_zero, add_sub_cancel_left]

include hu hOrtho in
/-- Split the original physical Fock space into the finite selected-mode Fock
factor and its complementary Fock factor, without changing its carrier. -/
theorem faceSelected_split_exists :
    ∃ J : Split (faceSelectedFock F u s) (faceRemainderFock F u s) H,
      ∀ f : {f : Amp // Amplitude f},
        F.expVec f = J.pair (faceSelectedExp F u s fun i => pairAmp (u i) f)
          (faceRemainderExp F u s f) := by
  obtain ⟨B, ⟨D⟩⟩ := hasSplit (faceSelectedFock F u s) (faceRemainderFock F u s)
  let w (f : {f : Amp // Amplitude f}) :=
    D.pair (faceSelectedExp F u s fun i => pairAmp (u i) f) (faceRemainderExp F u s f)
  have hTotal : Total w := by
    apply (totalSpan _).mpr
    refine ((totalSpan _).mp (faceSwap_pairTotal D (faceCoherent_total _) (faceCoherent_total _))).mono ?_
    apply Submodule.span_mono
    rintro _ ⟨⟨c, g⟩, rfl⟩
    let f := faceModeWave u s c + ((g : Amp) - faceFamilyAmplitude u s g)
    have hf : Amplitude f := amplitude_add (faceModeWave_valid hu c)
      (amplitude_sub g.2 (faceFamilyAmplitude_valid hu s g))
    have hSplit := faceSelected_reconstruct s hu hOrtho c g.2
    refine ⟨⟨f, hf⟩, ?_⟩
    change D.pair (faceSelectedExp F u s fun i => pairAmp (u i) f)
      (faceRemainderExp F u s ⟨f, hf⟩) = _
    rw [show (fun i : s => pairAmp (u i) f) = c from funext hSplit.1]
    congr 1
    exact Subtype.ext (congrArg F.expVec hSplit.2)
  have hGram : Matrix.gram ℂ (fun f : {f : Amp // Amplitude f} => F.expVec f) =
      Matrix.gram ℂ w := by
    ext f g
    simp only [Matrix.gram_apply, w, D.inner]
    change ⟪F.expVec f, F.expVec g⟫_ℂ =
      ⟪F.expVec (faceModeWave u s fun i => pairAmp (u i) f),
        F.expVec (faceModeWave u s fun i => pairAmp (u i) g)⟫_ℂ *
      ⟪F.expVec ((f : Amp) - faceFamilyAmplitude u s f),
        F.expVec ((g : Amp) - faceFamilyAmplitude u s g)⟫_ℂ
    rw [← faceFamilyAmplitude_modeWave u s f, ← faceFamilyAmplitude_modeWave u s g,
      faceFock_exp_pair F f.2 g.2,
      faceFock_exp_pair F (faceFamilyAmplitude_valid hu s f) (faceFamilyAmplitude_valid hu s g),
      faceFock_exp_pair F (amplitude_sub f.2 (faceFamilyAmplitude_valid hu s f))
        (amplitude_sub g.2 (faceFamilyAmplitude_valid hu s g)), ← Complex.exp_add,
      faceFamilyAmplitude_split_pair hu hOrtho f.2 g.2]
  obtain ⟨U, hU⟩ := totalEquiv (faceFock_coherent_total F) hTotal hGram
  exact ⟨transportSplit D U, fun f => (U.symm_apply_eq.mpr (hU f).symm).symm⟩

end QG.Scalar.Laboratory
