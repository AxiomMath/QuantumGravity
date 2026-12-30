import QG.ScalarModel.BlackHoles.Page
import QG.Scalar.BlackHoles.Records.Memory.Prefixes
import QG.Scalar.BlackHoles.Records.Memory.EntropyIso
import QG.Scalar.BlackHoles.Records.Memory.Entropy
import QG.Scalar.BlackHoles.Records.Memory.Decoder

/-! Logical qubit, one family of reached states and simultaneous cut estimates. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel RecordTape BH Witness Recognition

variable {α β : Type} [Fintype α] [Fintype β] {H K : Hilbert} {P : Tape}

/-- Include a labelled subregister without changing any of its matrix entries. -/
def labelIso (e : α ↪ β) : Iso (Register α) (Register β) :=
  let b := EuclideanSpace.basisFun α ℂ
  let c := EuclideanSpace.basisFun β ℂ
  let f := b.toBasis.constr ℂ (c ∘ e)
  f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    have he : f ∘ b.toBasis = c ∘ e := funext (fun i => b.toBasis.constr_basis ℂ _ i)
    rw [he]
    exact c.orthonormal.comp _ e.injective)

@[simp] theorem labelIso_ket (e : α ↪ β) (i : α) : labelIso e (ket i) = ket (e i) :=
  (EuclideanSpace.basisFun α ℂ).toBasis.constr_basis ℂ
    (EuclideanSpace.basisFun β ℂ ∘ e) i

def logicalBit : Iso Qubit Letters := labelIso ⟨Fin.succ, Fin.succ_injective _⟩

theorem logicalBit_ket (j : Fin 2) : logicalBit (ket j) = ket j.succ :=
  labelIso_ket ⟨Fin.succ, Fin.succ_injective _⟩ j

def readout (record : Channel Letters P.H) (blank : State P.H) (last : ℝ)
    (latest : 0 < last ∧ ∀ j, P.time j ∈ Set.Icc 0 last) : Page.Readout P where
  d := canonicalMarginals P
  record := record
  qubit := logicalBit
  basis := logicalBit_ket
  blank := blank
  last := last
  latest := latest

def bitChannel (Y : Page.Readout P) (y : ℝ) : Channel Qubit (Y.d.H (P.through y)) :=
  process (postChannel Y.record (Y.d.split (P.through y)).left) Y.qubit

theorem bitChannel_pull (Y : Page.Readout P) (y : ℝ) :
    (bitChannel Y y).pull = Y.bit y := rfl

theorem finiteCut (P : Tape) (B : P.Part) :
    FiniteDimensional ℂ ((canonicalMarginals P).H B).E :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Digits P B)))

attribute [local instance] finiteCut

/-- The entire nested family and all its entropy readings share the reached
state of a single channel, even at a time supporting several simultaneous digits. -/
theorem tapeLaw (A : Channel H P.H) (ρ : State H) :
    let d := canonicalMarginals P
    ∃ (τ : State P.H) (s : ∀ B, State (d.H B)), Reduced A.pull ρ τ ∧
      (∀ B, Reduced (d.read B) τ (s B) ∧ EntropyRead (s B) (entropy (s B))) ∧
      ∀ B C (h : B ⊆ C), Reduced (restriction h).pull (s C) (s B) := by
  obtain ⟨τ,hτ⟩ := channelState A ρ
  obtain ⟨s,hs,hr⟩ := all_reductions τ
  exact ⟨τ,s,fun T => (hτ T).symm,fun B => ⟨hs B, finiteEntropy (s B)⟩,hr⟩

theorem tapeSizes (τ : State P.H) (B : P.Part) :
    ∃ t, (canonicalMarginals P).size τ B t := by
  obtain ⟨s,h,_⟩ := all_reductions τ
  exact ⟨_,s B,h B,finiteEntropy (s B)⟩

theorem tapeSize_distance {ρ τ : State P.H} {B : P.Part} {s t δ : ℝ}
    (hs : (canonicalMarginals P).size ρ B s) (ht : (canonicalMarginals P).size τ B t)
    (hd : predual ρ τ ≤ δ) (hδ : δ ≤ 1) :
    |s-t| ≤ δ * (2 + Real.log (Fintype.card (Digits P B)) - Real.log δ) := by
  obtain ⟨u,hu,hs⟩ := hs
  obtain ⟨v,hv,ht⟩ := ht
  have h := entropy_continuity hs ht ((predual_all_cuts _ B hu hv).trans hd) hδ
  change |s-t| ≤ δ * (2 + Real.log (Module.finrank ℂ (EuclideanSpace ℂ (Digits P B))) -
      Real.log δ) at h
  rwa [finrank_euclideanSpace] at h

theorem choi_private [Nonempty α] (A : Channel (Register α) K) (τ : State K)
    {σ ω : Density (Idle K α)} (hσ : Applies A (bellDensity α) σ)
    (hω : Applies (prepare (Register α) τ) (bellDensity α) ω) (S : Set (State (Register α))) :
    PrivateLE A.pull (Fintype.card α * predual σ ω) S := by
  refine ⟨A,fun _ => rfl,le_trans (csInf_le ?_ ?_) (choi_completeError _ _ S hσ hω)⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨_,C,_,rfl⟩
    exact completeError_nonneg A C S
  · exact ⟨τ,_,prepareReplacement _ τ,rfl⟩

/-- One complementary Bell experiment controls both privacy and recovery.
Both conclusions allow arbitrary idle systems and any input promise. -/
theorem cut_decoupling {d : ℕ} [NeZero d] (V : Iso (Dits d) P.H) (B : P.Part)
    (τ : State (Register (Digits P Bᶜ))) :
    let J := tapeSplit P B
    ∃ σ ω, Applies (process J.right V) (bellDensity (Fin d)) σ ∧
      Applies (prepare (Dits d) τ) (bellDensity (Fin d)) ω ∧
      ∀ S, PrivateLE (isometry V ∘ J.right.pull) (d * predual σ ω) S ∧
        CanDecode (isometry V ∘ J.left.pull) (2 * Real.sqrt (d * predual σ ω)) S := by
  let J := tapeSplit P B
  obtain ⟨σ,hσ,_⟩ := extendedState (process J.right V) (bellDensity (Fin d))
  obtain ⟨ω,hω,_⟩ := extendedState (prepare (Dits d) τ) (bellDensity (Fin d))
  refine ⟨σ,ω,hσ,hω,fun S => ⟨?_, finiteDecode J V τ hσ hω S⟩⟩
  have h := choi_private (process J.right V) τ hσ hω S
  rw [Fintype.card_fin] at h
  exact h

end QG.Scalar.Records
