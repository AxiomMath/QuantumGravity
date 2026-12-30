import QG.Canonical.Stations
import QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

/-! Extend exact triple tests to all masks on the same marked frame. -/

noncomputable section
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.Stations
open QG.Canonical.MarkRead QG.Witness

namespace QG.Scalar.Measurements.Stations

open private generated_mono from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private left_mul from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

set_option autoImplicit false

private theorem generated_adjoint {K : Hilbert} {A : Algebra K} {X : Op K}
    (hX : X ∈ generated A) : X.adjoint ∈ generated A := by
  intro Y hY
  have hAdj : Y.adjoint ∈ commutant (A ∪ (fun T : Op K => T.adjoint) '' A) := by
    intro T hT
    have h : Commute Y T.adjoint := by
      rcases hT with hT | ⟨T, hT, rfl⟩
      · exact hY _ (Or.inr ⟨T, hT, rfl⟩)
      · rw [ContinuousLinearMap.adjoint_adjoint]
        exact hY T (Or.inl hT)
    exact h.star_left
  exact (hX _ hAdj).star_left

private theorem generated_commutes {K : Hilbert} {A B : Algebra K}
    (adjA : ∀ T ∈ A, T.adjoint ∈ A) (adjB : ∀ T ∈ B, T.adjoint ∈ B)
    (h : commutes A B) : commutes (generated A) (generated B) := by
  intro X hX Y hY
  have hGen (T : Op K) (hT : T ∈ B) : Commute X T := by
    apply hX
    rintro _ (hS | ⟨S, hS, rfl⟩)
    · exact (h hS T hT).symm
    · exact (h (adjA S hS) T hT).symm
  apply Commute.symm
  apply hY
  rintro _ (hT | ⟨T, hT, rfl⟩)
  · exact hGen _ hT
  · exact hGen _ (adjB T hT)

private theorem privateAccess_mono {H K : Hilbert} {A B : Algebra K}
    {Φ : Pull H K} {δ : ℝ} (h : A ⊆ B) (p : PrivateAccess Φ B δ) :
    PrivateAccess Φ A δ := by
  obtain ⟨⟨hΦ, σ, hσ⟩, hp⟩ := p
  exact ⟨⟨hΦ, σ, fun n ρ τ hτ hMarg T hT hBound =>
    hσ n ρ τ hτ hMarg T (fun i j => h (hT i j)) hBound⟩,
    fun n C hC => hp n C (fun T => h (hC T))⟩

private theorem jointDecoder_mono {H K : Hilbert} {A B : Algebra K}
    {Φ : Pull H K} {D : Channel K H} {δ : ℝ}
    (h : A ⊆ B) (p : JointDecoder Φ A D δ) : JointDecoder Φ B D δ := by
  have hComm : commutant B ⊆ commutant A := fun _ hT _ hX => hT _ (h hX)
  obtain ⟨hΦ, hD, hBell, hPriv, ν, hν⟩ := p
  exact ⟨hΦ, fun T => h (hD T), hBell, privateAccess_mono hComm hPriv,
    ν, fun R Z C hC J => hν R Z C (fun T => hComm (hC T)) J⟩

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {A : Slots P k} {C₅ : Encoder} {E : Code k C₅} {θ : P.box} {L C : ℝ}

private theorem markAlgebra_mono (W : Writer w S P A E θ L C) (t : ℝ)
    {M Q : Mask} (h : Q ⊆ M) : markAlgebra W t Q ⊆ markAlgebra W t M := by
  apply generated_mono
  apply Set.image_mono
  apply generated_mono
  refine Set.iUnion_mono fun i => Set.iUnion_mono' fun hi => ?_
  exact ⟨h hi, Set.Subset.rfl⟩

private theorem markAlgebra_commutes (W : Writer w S P A E θ L C) {t : ℝ}
    (ht : t ∈ (P.D θ.val).slab) (hL : 0 < L)
    (hc : PatchCommutation w (P.right θ.val θ.property) S)
    {M Q : Mask} (hMQ : Disjoint M Q) :
    commutes (markAlgebra W t M) (markAlgebra W t Q) := by
  let G (I : Mask) := ⋃ i ∈ I, atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t i
  have hAdj (I : Mask) (T : Op x.H) (hT : T ∈ G I) : T.adjoint ∈ G I := by
    simp only [G, Set.mem_iUnion] at hT ⊢
    obtain ⟨i, hi, hT⟩ := hT
    exact ⟨i, hi, generated_adjoint hT⟩
  have hField : commutes (generated (G M)) (generated (G Q)) := by
    apply generated_commutes (hAdj M) (hAdj Q)
    intro X hX Y hY
    simp only [G, Set.mem_iUnion] at hX hY
    obtain ⟨i, hi, hX⟩ := hX
    obtain ⟨j, hj, hY⟩ := hY
    have hij : i ≠ j := fun hij => Finset.disjoint_left.mp hMQ hi (hij ▸ hj)
    exact hc P.layer.range isOpen_Ioo (P.interior θ.val θ.property) (P.disks i) (P.disks j)
      (P.apart hij) t ht L hL hX Y hY
  let U (I : Mask) := W.lab.split.left.pull '' generated (G I)
  have hUAdj (I : Mask) (T : Op W.lab.H) (hT : T ∈ U I) : T.adjoint ∈ U I := by
    obtain ⟨X, hX, rfl⟩ := hT
    exact ⟨X.adjoint, generated_adjoint hX, pullAdjoint _ _⟩
  change commutes (generated (U M)) (generated (U Q))
  apply generated_commutes (hUAdj M) (hUAdj Q)
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  change W.lab.split.left.pull X * W.lab.split.left.pull Y =
    W.lab.split.left.pull Y * W.lab.split.left.pull X
  rw [← left_mul, ← left_mul, (hField hX Y hY).eq]

/-- At a supported date, the triple tests give recovery on every larger mask
and privacy on every mask of cardinality at most two. -/
theorem station_mark_masks (W : Writer w S P A E θ L C) {t δ : ℝ}
    (hL : 0 < L) (hc : PatchCommutation w (P.right θ.val θ.property) S)
    (hσ : 0 ≤ W.σ) (ht : t ∈ Set.Icc (3 * W.σ) P.time)
    (F : Frame w k L (fun i s => held S P θ L t (A.sample θ i s))
      (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t))
    (tested : ∀ Q : Mask, Q.card = 3 →
      ∃ D : Read F W.lab E Q (markAlgebra W t Q), Tested D (W.readAt t) δ) :
    ∀ M : Mask,
      (∀ Q : Mask, Q ⊆ M → Q.card = 3 →
        ∃ D : Read F W.lab E Q (markAlgebra W t Q), Tested D (W.readAt t) δ) ∧
      (3 < M.card → ThreeRecovery (W.readAt t) (markAlgebra W t M) δ) ∧
      (M.card ≤ 2 → PrivateAccess (W.readAt t) (markAlgebra W t M) δ) := by
  intro M
  refine ⟨fun Q _ hQ => tested Q hQ, ?_, ?_⟩
  · intro hM
    obtain ⟨Q, hQM, hQ⟩ := Finset.exists_subset_card_eq hM.le
    obtain ⟨D, hD⟩ := tested Q hQ
    exact ⟨D.message, jointDecoder_mono (markAlgebra_mono W t hQM) hD.1⟩
  · intro hM
    have hCard : 3 ≤ (Finset.univ \ M).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Q, hQM, hQ⟩ := Finset.exists_subset_card_eq hCard
    obtain ⟨D, hD⟩ := tested Q hQ
    have hDis : Disjoint M Q := by
      refine Finset.disjoint_left.mpr fun i hi hiQ => ?_
      exact (Finset.mem_sdiff.mp (hQM hiQ)).2 hi
    have hDate : t ∈ (P.D θ.val).slab :=
      P.future.2 θ.val θ.property ⟨(by positivity : 0 ≤ 3 * W.σ).trans ht.1, ht.2⟩
    exact privateAccess_mono (markAlgebra_commutes W hDate hL hc hDis) hD.1.2.2.2.1

end QG.Scalar.Measurements.Stations
