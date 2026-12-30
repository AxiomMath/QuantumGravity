import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence

/-! Compose the finite-compression comparisons through the common incident algebra. -/

noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Canonical.Null QG.Witness QG.Scalar.Records

variable {c : Constants} {x : Realized c} {n : ℕ}
  {e : QG.Canonical.Background x} {b C : ℝ} {z : Label}
  {D : Diamond e b z} {H : QG.ScalarModel.Null.Harmonics} {positive : Bool}

/-- The first algebra is the one on which the simulated channel can be read.
The second algebra supplies the tests of the original channel. -/
def CompressedFaceAccess {G : Hilbert} (I : Iso (Dits n) G) (M N : Algebra G) (δ : ℝ) : Prop :=
  ∃ F : Channel G G, (∀ T ∈ N, F.pull T ∈ M) ∧
    ∀ (i j : Fin n) (T : Op G), T ∈ N → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (F.pull T - T) (I (ket j))⟫_ℂ‖ ≤ δ

theorem CompressedFaceAccess.comp {G : Hilbert} {I : Iso (Dits n) G} {M A N : Algebra G}
    {δ ε : ℝ} (h : CompressedFaceAccess I M A δ) (h' : CompressedFaceAccess I A N ε) :
    CompressedFaceAccess I M N (δ + ε) := by
  obtain ⟨F, hF, hδ⟩ := h
  obtain ⟨G, hG, hε⟩ := h'
  refine ⟨postChannel F G, fun T hT => hF _ (hG T hT), ?_⟩
  intro i j T hT hnorm
  rw [postChannel_pull, ← sub_add_sub_cancel (F.pull (G.pull T)) (G.pull T) T,
    add_apply, inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add
    (hδ i j _ (hG T hT) ((pullNorm G.toOperation T).trans hnorm))
    (hε i j _ hT hnorm))

/-- The native entrance and the returned algebra are compared through a
single intermediate incident algebra on the same fixed compression. -/
theorem faceCompressionComparison_of_common_algebra (w : Field x)
    (J : Inverse H D positive C) (S : History → Tangent) (A : Set QG.ScalarModel.Null.Profile)
    (K : Set ℝ) (M₀ : Algebra x.H)
    (h : ∀ (n : ℕ) (I : Iso (Dits n) x.H) (δ : ℝ), 0 < δ →
      ∀ᶠ L in atTop, ∀ t ∈ K,
        let M := nativeAlgebra w J L A
        let N := (faceFlight w z L t).pull '' atMark w J S L t A
        CompressedFaceAccess I M M₀ δ ∧ CompressedFaceAccess I M₀ M δ ∧
          CompressedFaceAccess I N M₀ δ ∧ CompressedFaceAccess I M₀ N δ) :
    FaceCompressionComparison w J S A K := by
  apply faceCompressionComparison_of_incident
  intro n I δ hδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  filter_upwards [h n I (δ / 2) hhalf] with L hL t ht
  obtain ⟨hM, hM', hN, hN'⟩ := hL t ht
  obtain ⟨F, hF, hf⟩ := hM.comp hN'
  obtain ⟨G, hG, hg⟩ := hN.comp hM'
  have hsum : δ / 2 + δ / 2 = δ := add_halves δ
  rw [hsum] at hf hg
  exact ⟨F, G, hF, hG, hf, hg⟩

end QG.Scalar.Laboratory
