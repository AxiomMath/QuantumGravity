import QG.Scalar.Fields.Reconstruction.WaveCutCommutator
import QG.Scalar.Fields.Reconstruction.WaveCutGronwall

/-! First derivatives of the cut system form another symmetric principal
system. Iterating this construction keeps every commutator zeroth order
in the enlarged unknown. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel

abbrev WaveJetIndex (ι : Type*) := Option Axis × ι

def waveFirstJet {ι : Type*} [Fintype ι] (n : ℕ) (u : ι → WaveFourierL2) :
    WaveJetIndex ι → WaveFourierL2 :=
  fun i => i.1.elim (u i.2) (fun j => waveProjectDerivative n j u i.2)

/-- The principal matrix is a copy of the original on each jet block. -/
def waveJetPrincipal {ι R : Type*} [Zero R] (A : Axis → ι → ι → R) :
    Axis → WaveJetIndex ι → WaveJetIndex ι → R :=
  fun k i j => if i.1 = j.1 then A k i.2 j.2 else 0

/-- Differentiated principal coefficients multiply the gradient blocks,
and differentiated order-zero coefficients multiply the original block. -/
def waveJetLower {ι R : Type*} [AddZeroClass R] (A' : Axis → Axis → ι → ι → R)
    (B : ι → ι → R) (B' : Axis → ι → ι → R) :
    WaveJetIndex ι → WaveJetIndex ι → R :=
  fun i l => (if i.1 = l.1 then B i.2 l.2 else 0) + match i.1, l.1 with
    | none, _ => 0
    | some j, none => B' j i.2 l.2
    | some j, some k => A' j k i.2 l.2

theorem waveJetPrincipal_isSymm {ι : Type*} (A : Axis → Matrix ι ι ℝ)
    (hA : ∀ k, (A k).IsSymm) (k : Axis) :
    (Matrix.of (waveJetPrincipal A k)).IsSymm := by
  ext i j
  change (if j.1 = i.1 then A k j.2 i.2 else 0) =
    (if i.1 = j.1 then A k i.2 j.2 else 0)
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h.symm, ite_eq_left h, (hA k).apply i.2 j.2]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

private theorem jet_principal_apply {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (u : ι → WaveFourierL2)
    (k : Axis) (i : WaveJetIndex ι) :
    (∑ l, waveCoefficientMul (waveJetPrincipal A k i l)
      (spatialWaveCutDerivative n k (waveFirstJet n u l))) =
    ∑ l : ι, waveCoefficientMul (A k i.2 l)
      (spatialWaveCutDerivative n k (waveFirstJet n u (i.1,l))) := by
  classical
  rw [Fintype.sum_prod_type]
  have he (o : Option Axis) : (∑ l : ι, waveCoefficientMul (waveJetPrincipal A k i (o,l))
      (spatialWaveCutDerivative n k (waveFirstJet n u (o,l)))) =
      if i.1 = o then ∑ l : ι, waveCoefficientMul (A k i.2 l)
        (spatialWaveCutDerivative n k (waveFirstJet n u (i.1,l))) else 0 := by
    by_cases h : i.1 = o
    · simp [waveJetPrincipal, h]
    · simp [waveJetPrincipal, h]
  simp_rw [he, eq_comm (a := i.1)]
  simp

private theorem jet_lower_diagonal_apply {ι : Type*} [Fintype ι] (n : ℕ)
    (B : ι → ι → WaveCoefficient) (u : ι → WaveFourierL2) (i : WaveJetIndex ι) :
    (∑ l : WaveJetIndex ι, waveCoefficientMul (if i.1 = l.1 then B i.2 l.2 else 0)
      (spatialWaveCutoff n (waveFirstJet n u l))) =
    ∑ l : ι, waveCoefficientMul (B i.2 l) (spatialWaveCutoff n (waveFirstJet n u (i.1,l))) := by
  classical
  rw [Fintype.sum_prod_type]
  have he (o : Option Axis) : (∑ l : ι, waveCoefficientMul (if i.1 = o then B i.2 l else 0)
      (spatialWaveCutoff n (waveFirstJet n u (o,l)))) =
      if i.1 = o then ∑ l : ι, waveCoefficientMul (B i.2 l)
        (spatialWaveCutoff n (waveFirstJet n u (i.1,l))) else 0 := by
    by_cases h : i.1 = o <;> simp [h]
  simp_rw [he, eq_comm (a := i.1)]
  simp

private theorem jet_lower_extra_none {ι : Type*} [Fintype ι] (n : ℕ)
    (A' : Axis → Axis → ι → ι → WaveCoefficient) (B' : Axis → ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) (i : ι) :
    (∑ l : WaveJetIndex ι, waveCoefficientMul (match (none : Option Axis), l.1 with
        | none, _ => 0
        | some q, none => B' q i l.2
        | some q, some k => A' q k i l.2)
      (spatialWaveCutoff n (waveFirstJet n u l))) = 0 := by simp

private theorem jet_lower_extra_some {ι : Type*} [Fintype ι] (n : ℕ)
    (A' : Axis → Axis → ι → ι → WaveCoefficient) (B' : Axis → ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) (j : Axis) (i : ι) :
    (∑ l : WaveJetIndex ι, waveCoefficientMul (match (some j : Option Axis), l.1 with
        | none, _ => 0
        | some q, none => B' q i l.2
        | some q, some k => A' q k i l.2)
      (spatialWaveCutoff n (waveFirstJet n u l))) = waveCutCore n (A' j) (B' j) u i := by
  rw [Fintype.sum_prod_type, Fintype.sum_option, waveCutCore_apply, add_comm]
  change (∑ k : Axis, ∑ l : ι, waveCoefficientMul (A' j k i l)
    (spatialWaveCutoff n (spatialWaveCutDerivative n k (u l)))) +
    (∑ l : ι, waveCoefficientMul (B' j i l) (spatialWaveCutoff n (u l))) = _
  simp only [spatialWaveCutoff_cutDerivative]

theorem waveCutCore_firstJet_none {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (A' : Axis → Axis → ι → ι → WaveCoefficient)
    (B : ι → ι → WaveCoefficient) (B' : Axis → ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) (i : ι) :
    waveCutCore n (waveJetPrincipal A) (waveJetLower A' B B') (waveFirstJet n u) (none,i) =
      waveCutCore n A B u i := by
  rw [waveCutCore_apply]
  simp_rw [jet_principal_apply]
  rw [show (∑ l : WaveJetIndex ι, waveCoefficientMul (waveJetLower A' B B' (none,i) l)
      (spatialWaveCutoff n (waveFirstJet n u l))) =
      ∑ l : WaveJetIndex ι, waveCoefficientMul
        (if (none : Option Axis) = l.1 then B i l.2 else 0)
        (spatialWaveCutoff n (waveFirstJet n u l)) by simp [waveJetLower]]
  rw [jet_lower_diagonal_apply n B u (none,i), waveCutCore_apply n A B]
  rfl

theorem waveCutCore_firstJet_some {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (A' : Axis → Axis → ι → ι → WaveCoefficient)
    (B : ι → ι → WaveCoefficient) (B' : Axis → ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) (j : Axis) (i : ι) :
    waveCutCore n (waveJetPrincipal A) (waveJetLower A' B B') (waveFirstJet n u) (some j,i) =
      waveCutCore n A B (waveProjectDerivative n j u) i + waveCutCore n (A' j) (B' j) u i := by
  rw [waveCutCore_apply]
  simp_rw [jet_principal_apply]
  have h := jet_lower_diagonal_apply n B u (some j,i)
  have hextra := jet_lower_extra_some n A' B' u j i
  simp only [waveJetLower, map_add, add_apply, Finset.sum_add_distrib]
  rw [h,hextra, ← add_assoc, waveCutCore_apply n A B]
  rfl

theorem waveFirstJet_inRange {ι : Type*} [Fintype ι] (n : ℕ) (u : ι → WaveFourierL2)
    (hu : waveProject n u = u) :
    waveProject n (waveFirstJet n u) = waveFirstJet n u := by
  funext ⟨o,i⟩
  cases o with
  | none => exact congrFun hu i
  | some j => exact congrFun (waveProject_projectDerivative n j u) i

/-- One spatial derivative of the full cut system is an explicit new
system of the same class. The source uses the actual spatial
derivatives; every derivative has the same projection and orientation. -/
theorem waveFirstJet_hasDerivAt {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (A' : Axis → Axis → ι → ι → WaveCoefficient)
    (B : ι → ι → WaveCoefficient) (B' : Axis → ι → ι → WaveCoefficient)
    (a : Axis → ι → ι → Space3 → ℂ) (b : ι → ι → Space3 → ℂ)
    (hA : ∀ k i l, Differentiable ℝ (a k i l)) (hB : ∀ i l, Differentiable ℝ (b i l))
    (ha : ∀ k i l, ⇑(A k i l) =ᵐ[volume] a k i l) (hb : ∀ i l, ⇑(B i l) =ᵐ[volume] b i l)
    (ha' : ∀ j k i l, ⇑(A' j k i l) =ᵐ[volume] fun x => fderiv ℝ (a k i l) x (axis j))
    (hb' : ∀ j i l, ⇑(B' j i l) =ᵐ[volume] fun x => fderiv ℝ (b i l) x (axis j))
    (u : ℝ → ι → WaveFourierL2) (s : ι → WaveFourierL2)
    (s' : Axis → ι → WaveFourierL2) (t : ℝ)
    (hs : ∀ j, waveProjectDerivative n j s = waveProject n (s' j))
    (hder : HasDerivAt u (waveProject n (waveCutCore n A B (u t) + s)) t) :
    HasDerivAt (fun τ => waveFirstJet n (u τ))
      (waveProject n (waveCutCore n (waveJetPrincipal A) (waveJetLower A' B B') (waveFirstJet n (u t)) +
        (fun i => i.1.elim (s i.2) (fun j => s' j i.2)))) t := by
  apply hasDerivAt_pi.mpr
  rintro ⟨o,i⟩
  cases o with
  | none =>
      have h := (hasDerivAt_pi.mp hder) i
      refine h.congr_deriv ?_
      change spatialWaveCutoff n (waveCutCore n A B (u t) i + s i) =
        spatialWaveCutoff n (waveCutCore n (waveJetPrincipal A) (waveJetLower A' B B')
          (waveFirstJet n (u t)) (none,i) + s i)
      rw [waveCutCore_firstJet_none]
  | some j =>
      have hd := waveCut_evolution_derivative n j A (A' j) B (B' j) a b hA hB ha hb
        (ha' j) (hb' j) u s (s' j) t (hs j) hder
      have h := (hasDerivAt_pi.mp hd) i
      refine h.congr_deriv ?_
      change spatialWaveCutoff n (waveCutCore n A B (waveProjectDerivative n j (u t)) i +
        (waveCutCore n (A' j) (B' j) (u t) i + s' j i)) =
        spatialWaveCutoff n (waveCutCore n (waveJetPrincipal A) (waveJetLower A' B B')
          (waveFirstJet n (u t)) (some j,i) + s' j i)
      rw [waveCutCore_firstJet_some, add_assoc]

end QG.Scalar.Fields
