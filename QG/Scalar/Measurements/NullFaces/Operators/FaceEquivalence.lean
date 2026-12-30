import QG.Scalar.Measurements.NullFaces.Operators.FaceCompression
import QG.Scalar.Measurements.NullFaces.Operators.FaceAtMark
import QG.Witness.Frames

/-! Native face comparisons on a common incident promise. -/

noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Canonical.Null QG.Canonical.Stations
open QG.Witness QG.Scalar.Integration QG.Scalar.Records

variable {c : Constants} {x : Realized c}

/-- The simulator is chosen on the full carrier before the output channel.
Its exact access property survives passage from matrix coefficients on the
incident cutoff to complete error on the original promise. -/
theorem simulates_of_face_compression {n : ℕ} [Nonempty (Fin n)]
    {M N : Algebra x.H} {P : Set (State x.H)} (U V C : Channel x.H x.H)
    (I : Iso (Dits n) x.H) {e τ : ℝ} (he : 0 ≤ e)
    (hTail : ∀ σ ∈ P, promisedStockEnergy σ (1 - projector I) ≤ τ)
    (hAccess : ∀ T ∈ N, C.pull T ∈ M)
    (hEntries : ∀ (i j : Fin n) (T : Op x.H), T ∈ N → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (U.pull (C.pull T) - V.pull T) (I (ket j))⟫_ℂ‖ ≤ e) :
    QG.ScalarModel.Null.Simulates M N P U.pull V.pull ((n : ℝ)^2 * e + 4 * Real.sqrt τ) := by
  refine ⟨C, hAccess, fun K D hD => ?_⟩
  let A := postChannel (postChannel U C) D
  let B := postChannel V D
  refine ⟨A, B, fun _ => ⟨rfl, rfl⟩, ?_⟩
  exact completeError_le_face_compression A B P I he hTail fun i j T hT =>
    hEntries i j (D.pull T) (hD T) ((pullNorm D.toOperation T).trans hT)

private def identityChannel (x : Realized c) : Channel x.H x.H :=
  rotation (LinearIsometryEquiv.refl ℂ x.H.E)

private theorem identityChannel_pull (T : Op x.H) : (identityChannel x).pull T = T := by
  rw [identityChannel, rotationPull]
  exact ContinuousLinearMap.ext fun _ => rfl

private def flightUnitary (w : Field x) (z : Label) (L t : ℝ) : Unitary x.H x.H :=
  (QG.ScalarModel.Null.entrance w z L).trans (x.wait (L*t))

/-- The canonical entrance followed by the actual wait, as a normal channel. -/
def faceFlight (w : Field x) (z : Label) (L t : ℝ) : Channel x.H x.H :=
  rotation (flightUnitary w z L t)

theorem faceFlight_pull (w : Field x) (z : Label) (L t : ℝ) (T : Op x.H) :
    (faceFlight w z L t).pull T =
      (pullOp (QG.ScalarModel.Null.entrance w z L) ∘ waitMap x (L*t)) T := by
  rw [faceFlight, rotationPull]
  exact ContinuousLinearMap.ext fun _ => rfl

variable {e : QG.Canonical.Background x} {b C : ℝ} {z : Label}
  {D : Diamond e b z} {H : QG.ScalarModel.Null.Harmonics} {positive : Bool}

/-- The same finite-rank incident cutoff is used in both directions,
uniformly over the promised marginals at large scale. -/
def FaceInputTightness (w : Field x) (J : Inverse H D positive C) (W : ℝ) : Prop :=
  ∀ τ > (0 : ℝ), ∃ (n : ℕ) (_ : Nonempty (Fin n)) (I : Iso (Dits n) x.H),
    ∀ᶠ L in atTop, ∀ σ ∈ Promise w J L W, promisedStockEnergy σ (1 - projector I) ≤ τ

/-- Exact algebra access and estimates on the compressed field tests at
the actual mark. The two normal maps are chosen before the tests. -/
def FaceCompressionComparison (w : Field x) (J : Inverse H D positive C)
    (S : History → Tangent) (A : Set QG.ScalarModel.Null.Profile) (K : Set ℝ) : Prop :=
  ∀ (n : ℕ) (I : Iso (Dits n) x.H) (δ : ℝ), 0 < δ →
    ∀ᶠ L in atTop, ∀ t ∈ K,
      let M := nativeAlgebra w J L A
      let N := atMark w J S L t A
      let V := faceFlight w z L t
      ∃ F G : Channel x.H x.H,
        (∀ T ∈ N, F.pull T ∈ M) ∧ (∀ T ∈ M, G.pull T ∈ N) ∧
        (∀ (i j : Fin n) (T : Op x.H), T ∈ N → ‖T‖ ≤ 1 →
          ‖⟪I (ket i), (F.pull T - V.pull T) (I (ket j))⟫_ℂ‖ ≤ δ) ∧
        (∀ (i j : Fin n) (T : Op x.H), T ∈ M → ‖T‖ ≤ 1 →
          ‖⟪I (ket i), (V.pull (G.pull T) - T) (I (ket j))⟫_ℂ‖ ≤ δ)

/-- Transport the two approximating channels from the common incident
coordinates to the physical mark. Membership is exact in both directions;
the comparison uses the same compressed incident vectors. -/
theorem faceCompressionComparison_of_incident (w : Field x) (J : Inverse H D positive C)
    (S : History → Tangent) (A : Set QG.ScalarModel.Null.Profile) (K : Set ℝ)
    (h : ∀ (n : ℕ) (I : Iso (Dits n) x.H) (δ : ℝ), 0 < δ →
      ∀ᶠ L in atTop, ∀ t ∈ K,
        let M := nativeAlgebra w J L A
        let N := (faceFlight w z L t).pull '' atMark w J S L t A
        ∃ F G : Channel x.H x.H,
          (∀ T ∈ N, F.pull T ∈ M) ∧ (∀ T ∈ M, G.pull T ∈ N) ∧
          (∀ (i j : Fin n) (T : Op x.H), T ∈ N → ‖T‖ ≤ 1 →
            ‖⟪I (ket i), (F.pull T - T) (I (ket j))⟫_ℂ‖ ≤ δ) ∧
          (∀ (i j : Fin n) (T : Op x.H), T ∈ M → ‖T‖ ≤ 1 →
            ‖⟪I (ket i), (G.pull T - T) (I (ket j))⟫_ℂ‖ ≤ δ)) :
    FaceCompressionComparison w J S A K := by
  intro n I δ hδ
  filter_upwards [h n I δ hδ] with L hL t ht
  obtain ⟨F, G, hF, hG, hf, hg⟩ := hL t ht
  let U := flightUnitary w z L t
  let V := faceFlight w z L t
  let R := rotation U.symm
  have hVR (T : Op x.H) : V.pull (R.pull T) = T := by
    change (rotation U).pull ((rotation U.symm).pull T) = T
    rw [rotationPull, rotationPull, cancelPull]
  have hRV (T : Op x.H) : R.pull (V.pull T) = T := by
    change (rotation U.symm).pull ((rotation U).pull T) = T
    rw [rotationPull, rotationPull]
    simpa only [LinearIsometryEquiv.symm_symm] using cancelPull U.symm T
  refine ⟨postChannel F V, postChannel R G, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact hF _ ⟨T, hT, rfl⟩
  · intro T hT
    obtain ⟨Q, hQ, he⟩ := hG T hT
    change R.pull (G.pull T) ∈ atMark w J S L t A
    rwa [← he, hRV]
  · intro i j T hT hnT
    exact hf i j (V.pull T) ⟨T, hT, rfl⟩ ((pullNorm V.toOperation T).trans hnT)
  · intro i j T hT hnT
    change ‖⟪I (ket i), (V.pull (R.pull (G.pull T)) - T) (I (ket j))⟫_ℂ‖ ≤ δ
    rw [hVR]
    exact hg i j T hT hnT

/-- On the same reached channel and input promise, the upper price and the
positive-seed lower price are uniform as the scale grows. -/
def FaceEnergyBounds (w : Field x) (J : Inverse H D positive C)
    (W : ℝ) (K : Set ℝ) (B : ℝ) : Prop :=
  ∀ᶠ L in atTop, ∀ t ∈ K,
    let V := faceFlight w z L t
    (∀ ρ ∈ Promise w J L W, ∃ σ, Reduced V.pull ρ σ ∧
      MeanBound σ x.D.energy (B * (L + c.hbar*W/(L*b)))) ∧
    (positive → ∃ σ, VacuumRestriction x V.pull σ ∧ L/B ≤ stateMean σ x.D.energy)

private theorem simulates_mono_error {M N : Algebra x.H} {P : Set (State x.H)}
    {U V : Pull x.H x.H} {δ ε : ℝ}
    (h : QG.ScalarModel.Null.Simulates M N P U V δ) (hle : δ ≤ ε) :
    QG.ScalarModel.Null.Simulates M N P U V ε := by
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C, hc, fun K p hp => ?_⟩
  obtain ⟨A, B, hAB, he⟩ := h K p hp
  exact ⟨A, B, hAB, he.trans hle⟩

set_option maxHeartbeats 600000 in
/-- At each stipulated geometry, two compressed whole-algebra access
estimates and incident tightness supply the two canonical simulations.
The same promise also goes into the reached energy bound. -/
theorem faceEquivalence_of_finite_compression (w : Field x) (J : Inverse H D positive C)
    (S : History → Tangent)
    (hTight : ∀ W > 0, FaceInputTightness w J W)
    (hComp : ∀ A, QG.ScalarModel.Null.realClosed D.B A → ∀ K, IsCompact K → K ⊆ D.slab →
      FaceCompressionComparison w J S A K)
    (hPrice : ∀ W > 0, ∀ K, IsCompact K → K ⊆ D.slab →
      ∃ B > 0, FaceEnergyBounds w J W K B) :
    Equivalence w J S := by
  intro A hA W hW K hK hKD
  obtain ⟨B, hB, hPrice⟩ := hPrice W hW K hK hKD
  refine ⟨B, hB, fun ε hε => ?_⟩
  let τ := (ε / 8)^2
  have hτ : 0 < τ := sq_pos_of_pos (by positivity)
  obtain ⟨n, hn, I, hTail⟩ := hTight W hW τ hτ
  let : Nonempty (Fin n) := hn
  let δ := ε / (2 * ((n : ℝ)^2 + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound : (n : ℝ)^2 * δ + 4 * Real.sqrt τ ≤ ε := by
    have ht : Real.sqrt τ = ε / 8 := Real.sqrt_sq (by positivity)
    rw [ht]
    have hh : (n : ℝ)^2 * δ ≤ ε / 2 := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * ((n : ℝ)^2 + 1))]
      nlinarith
    linarith
  filter_upwards [hTail, hComp A hA K hK hKD n I δ hδ, hPrice] with L hTail hLD hPrice
  intro t ht
  obtain ⟨F, G, hF, hG, hForward, hReverse⟩ := hLD t ht
  let V := faceFlight w z L t
  let U := identityChannel x
  have hU : (U.pull : Pull x.H x.H) = identityOp x.H := funext identityChannel_pull
  have hV : (V.pull : Pull x.H x.H) =
      pullOp (QG.ScalarModel.Null.entrance w z L) ∘ waitMap x (L*t) := funext (faceFlight_pull w z L t)
  have f := simulates_mono_error
    (simulates_of_face_compression U V F I hδ.le hTail hF (by
      simpa only [U, identityChannel_pull] using hForward)) hbound
  have g := simulates_mono_error
    (simulates_of_face_compression V U G I hδ.le hTail hG (by
      simpa only [U, identityChannel_pull] using hReverse)) hbound
  rw [hU, hV] at f g
  have prices := hPrice t ht
  change (∀ ρ ∈ Promise w J L W, ∃ σ, Reduced V.pull ρ σ ∧ _) ∧
    (positive → ∃ σ, VacuumRestriction x V.pull σ ∧ _) at prices
  rw [hV] at prices
  exact ⟨f, g, prices⟩

set_option maxHeartbeats 400000 in
/-- The compressed comparison supplies both simulations to the existing
closed-patch and moving-shell proof on each supplied Ward inverse. -/
theorem atFace_of_finite_compression (w : Field x) (J : Inverse Barriers.modes D positive C)
    (S : History → Tangent)
    (hTight : ∀ W > 0, FaceInputTightness w J W)
    (hComp : ∀ A, QG.ScalarModel.Null.realClosed D.B A → ∀ K, IsCompact K → K ⊆ D.slab →
      FaceCompressionComparison w J S A K)
    (hPrice : ∀ W > 0, ∀ K, IsCompact K → K ⊆ D.slab →
      ∃ B > 0, FaceEnergyBounds w J W K B) :
    AtFace w S J :=
  atFace_of_equivalence w J S (faceEquivalence_of_finite_compression w J S hTight hComp hPrice)

end QG.Scalar.Laboratory
