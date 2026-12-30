import QG.Scalar.Scattering.AnnularFrames.CellContinuationCompact

/-! The signed, bounded-length compressed prefix lists and their fitted images. -/

noncomputable section

open Set Filter
open scoped Topology

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.RadialDelay Canonical.UpperClock Canonical.CellFrame

variable {c : Constants} (x : Realized c)

/-- The fixed energy compression for every whole factor of layer `i`,
including the final factor. The cut uses the normalized free energy. -/
def continuationCut (i : ℕ) : Op x.H :=
  x.F.energy.P ((fun e => e / c.mass) ⁻¹' Iic ((2 : ℝ) ^ (10 * (i + 3))))

/-- The prefix keeps the same sign and complete continuation at every step. -/
def compressedContinuationPrefix {ι : Type*} (i : ℕ)
    (T : Bool → ι → ℕ → Op x.H) (b : Bool) (a : ι) : ℕ → x.H.E → x.H.E
  | 0 => id
  | n + 1 => fun v =>
      continuationCut x i (T b a n (compressedContinuationPrefix i T b a n v))

variable {x}

/-- One layer's exact signed prefix list, with the empty prefix included. -/
def signedContinuationList {ι : Type*} (i n : ℕ) (T : Bool → ι → ℕ → Op x.H)
    (K : Bool → Set x.H.E) : Set x.H.E :=
  {w | ∃ b a k v, k ≤ n ∧ v ∈ K b ∧ compressedContinuationPrefix x i T b a k v = w}

private theorem prefixList_totallyBounded {ι : Type*} (i : ℕ)
    (T : Bool → ι → ℕ → Op x.H) (K : Bool → Set x.H.E)
    (hK : ∀ b, TotallyBounded (K b)) (n : ℕ)
    (hN : ∀ k < n, ∀ b a, ‖T b a k‖ ≤ 1)
    (hT : ∀ k < n, ∀ v, TotallyBounded (range (fun p : Bool × ι => T p.1 p.2 k v))) :
    TotallyBounded (signedContinuationList i n T K) := by
  induction n with
  | zero =>
    apply ((hK false).union (hK true)).subset
    rintro _ ⟨b, a, k, v, hk, hv, rfl⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    cases b <;> simp [compressedContinuationPrefix, hv]
  | succ n ih =>
    let S := signedContinuationList i n T K
    let R (p : Bool × ι) := T p.1 p.2 n
    have hS : TotallyBounded S := ih
      (fun k hk => hN k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      (fun k hk => hT k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have hR : TotallyBounded (continuationImages R S) :=
      continuationImages_totallyBounded R (hT n (Nat.lt_succ_self n))
        (fun p => hN n (Nat.lt_succ_self n) p.1 p.2) zero_le_one hS
    have hCut : TotallyBounded (continuationCut x i '' continuationImages R S) :=
      hR.image (continuationCut x i).uniformContinuous
    apply (hS.union hCut).subset
    rintro _ ⟨b, a, k, v, hk, hv, rfl⟩
    rcases lt_or_eq_of_le hk with hk' | rfl
    · exact Or.inl ⟨b, a, k, v, Nat.le_of_lt_succ hk', hv, rfl⟩
    · refine Or.inr ⟨_, mem_iUnion.mpr ⟨(b,a), _, ?_, rfl⟩, rfl⟩
      exact ⟨b, a, n, v, le_rfl, hv, rfl⟩

/-- A common finite list of neighboring layers for a high cell,
indexed by the dyadic layer of its lower endpoint. -/
def fittedCellLayer (M : UpperMesh) (j : ℕ) : ℕ := Nat.log 2 ⌊M.edge j⌋₊

def fittedCellLayers (M : UpperMesh) (j : ℕ) : Finset ℕ :=
  Finset.Icc (fittedCellLayer M j - 1) (fittedCellLayer M j + 1)

variable {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V)

/-- The actual choice list on the free side after `D_fit`, with all
bounded-length signed prefixes of the neighboring layers. -/
def fittedContinuationList {ι : Type*} (j : ℕ) (N : ℕ → ℕ)
    (T : ℕ → Bool → ι → ℕ → Op x.H) (K : ℕ → Bool → Set x.H.E) : Set x.H.E :=
  closure (F.map '' (⋃ i ∈ fittedCellLayers M j, signedContinuationList i (N i) (T i) (K i)))

/-- The exact fitted continuation list is compact in the original Fock norm. -/
theorem fittedContinuationList_compact {ι : Type*} (j : ℕ) (N : ℕ → ℕ)
    (T : ℕ → Bool → ι → ℕ → Op x.H) (K : ℕ → Bool → Set x.H.E)
    (hK : ∀ i b, TotallyBounded (K i b))
    (hN : ∀ i k, k < N i → ∀ b a, ‖T i b a k‖ ≤ 1)
    (hT : ∀ i k, k < N i → ∀ v,
      TotallyBounded (range (fun p : Bool × ι => T i p.1 p.2 k v))) :
    IsCompact (fittedContinuationList F j N T K) := by
  have hClosed (i : ℕ) : IsCompact
      (closure (signedContinuationList i (N i) (T i) (K i))) :=
    (prefixList_totallyBounded i (T i) (K i) (hK i) (N i) (hN i) (hT i)).closure
      |>.isCompact_of_isClosed isClosed_closure
  have hUnion : IsCompact (⋃ i ∈ fittedCellLayers M j,
      closure (signedContinuationList i (N i) (T i) (K i))) :=
    (fittedCellLayers M j).finite_toSet.isCompact_biUnion fun i _ => hClosed i
  have hOriginal : TotallyBounded (⋃ i ∈ fittedCellLayers M j,
      signedContinuationList i (N i) (T i) (K i)) :=
    hUnion.totallyBounded.subset fun _ hw => by
      obtain ⟨i, hi, hw'⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion₂.mpr ⟨i, hi, subset_closure hw'⟩
  exact (hOriginal.image F.map.isometry.uniformContinuous).closure.isCompact_of_isClosed
    isClosed_closure

/-- Install one physical polynomial source projector on all continuation
lists at once, with the original fitted cuts and dyadic tolerances. -/
theorem exists_fittedContinuationProjection {ι : Type*} {high : ℝ} (hHigh : M.B ≤ high)
    (massFloor : ℝ) (N : ℕ → ℕ) (T : ℕ → Bool → ι → ℕ → Op x.H)
    (K : ℕ → Bool → Set x.H.E)
    (hK : ∀ i b, TotallyBounded (K i b))
    (hN : ∀ i k, k < N i → ∀ b a, ‖T i b a k‖ ≤ 1)
    (hT : ∀ i k, k < N i → ∀ v,
      TotallyBounded (range (fun p : Bool × ι => T i p.1 p.2 k v))) :
    ∃ D : ℕ → ℕ,
      let Qa := fittedPolynomialProjection F massFloor high D
      spatiallyEquivariant x Qa ∧
      (∀ j u, u ∈ fittedContinuationList F j N T K →
        ‖fittedSourceCut F massFloor high j u - cellProjection x M j (Qa u)‖ <
          Real.exp (-((2 : ℝ) ^ fittedCellLayer M j))) ∧
      (fittedSourceFrame F massFloor high (fittedPolynomialTests D)).projects x Qa ∧
      decaysOnFree x Qa :=
  exists_fittedPolynomialProjection F massFloor high hHigh (fun j => fittedContinuationList F j N T K)
    (fun j => fittedContinuationList_compact F j N T K hK hN hT) _ fun _ => Real.exp_pos _

end QG.Scalar.Scattering.AnnularFrame
