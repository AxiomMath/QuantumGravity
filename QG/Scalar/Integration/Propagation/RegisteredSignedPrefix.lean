import QG.Scalar.Integration.Propagation.RegisteredPhysicalLists

/-! The signed physical words give exact prefixes on the registered
continuation lists, with the original cut after each whole factor. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Scattering Scattering.AnnularFrame Scattering.ParticleCalibration

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData}

/-- An extra unitary is a one-piece whole factor. -/
theorem extra_mem_factors (S : RadialRegistration.Selection c A) (σ : ℝ) (T : Table c)
    (B : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces : ℕ → ℕ) {i : ℕ} {u : Unitary completedHilbert completedHilbert}
    (hp : 0 < pieces i) (hu : u ∈ extra i) :
    u ∈ factors S σ T B extra pieces i := by
  unfold factors
  generalize pieces i = n at hp ⊢
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ n ih =>
    cases n with
    | zero =>
      refine Or.inr ⟨u, Or.inl (Or.inl (Or.inl (Or.inl hu))),
        LinearIsometryEquiv.refl ℂ _, rfl, ?_⟩
      ext v
      rfl
    | succ n => exact Or.inl (ih (Nat.zero_lt_succ n))

/-- One word represents both signs at all layers. Its prefixes and fitted
images retain the cuts and the original stock vectors. -/
theorem signed_prefix (S : RadialRegistration.Selection c A) (σ : ℝ) (T : Table c)
    (B : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces N length : ℕ → ℕ)
    (a : ℕ → Bool → ℕ → Unitary completedHilbert completedHilbert)
    (ha : ∀ i b k, a i b k ∈ factors S σ T B extra pieces i) :
    let ops := factors S σ T B extra pieces
    let K := stock S σ T B extra pieces N
    let X := S.core.fullSignedRealization
    ∃ w : Words ops,
      (∀ i b k, letter ops i b w k = unitaryOp (a i b k)) ∧
      (∀ i b k v, compressedContinuationPrefix X i (letter ops i) b w k v =
        compressedContinuationPrefix X i (fun b (_ : Unit) l => unitaryOp (a i b l)) b () k v) ∧
      ∀ j i, i ∈ fittedCellLayers S.mesh j → ∀ b k v, k ≤ length i → v ∈ K i b →
        S.fit.map (compressedContinuationPrefix X i
          (fun b (_ : Unit) l => unitaryOp (a i b l)) b () k v) ∈
          fittedContinuationList S.fit j length (letter ops) K := by
  dsimp only
  let ops := factors S σ T B extra pieces
  let K := stock S σ T B extra pieces N
  let X := S.core.fullSignedRealization
  let w : Words ops := fun i b k =>
    ⟨a i b k, ha i b k⟩
  have hLetter (i : ℕ) (b : Bool) (k : ℕ) : letter ops i b w k = unitaryOp (a i b k) := rfl
  have hPrefix (i : ℕ) (b : Bool) (k : ℕ) (v : completedHilbert.E) :
      compressedContinuationPrefix X i (letter ops i) b w k v =
        compressedContinuationPrefix X i (fun b (_ : Unit) l => unitaryOp (a i b l)) b () k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [compressedContinuationPrefix, hLetter, ih]
      rfl
  refine ⟨w, hLetter, hPrefix, ?_⟩
  intro j i hi b k v hk hv
  rw [← hPrefix i b k v]
  change _ ∈ closure (S.fit.map '' (⋃ i ∈ fittedCellLayers S.mesh j,
    signedContinuationList (x := X) i (length i) (letter ops i) (K i)))
  exact subset_closure ⟨_, mem_iUnion₂.mpr ⟨i, hi, prefix_mem X (K i) hk w b hv⟩, rfl⟩

end QG.Scalar.Integration.RegisteredContinuation
