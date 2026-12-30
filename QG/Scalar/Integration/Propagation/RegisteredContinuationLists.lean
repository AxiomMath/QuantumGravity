import QG.Scalar.Integration.Propagation.RegisteredContinuationFactors

/-! Compact reference and simultaneous site lists. Each whole
factor precedes its energy compression. The same list accepts
the two signed prefixes on the original carrier. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Fields Scattering.AnnularFrame

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Hilbert}

/-- Use the undisplaced fluctuations, the soft preparations and
the actual band joins. The changes may depend on each continuation. -/
def inputs (p : Packets x) (w : Field x) (N : ℕ) (B : ℝ≥0)
    (changes : Set (Unitary x.H x.H)) : Set x.H.E :=
  let F := fluctuations p N B
  F ∪ {u | ∃ U ∈ changes, ∃ v ∈ F, U v = u} ∪
    {u | ∃ r ∈ Icc (-(B : ℝ)) B, ∃ f ∈ amplitudes c B, ∃ v ∈ F, ∃ a ∈ F,
      ∃ i ∈ changes, ∃ z ∈ changes, ∃ o ∈ changes,
      physicalLayerJoin x r (rawSoftLayerColumn w i z o f v) a = u}

theorem inputs_totallyBounded (p : Packets x) (w : Field x) (N : ℕ) (B : ℝ≥0)
    {changes : Set (Unitary x.H x.H)} (h : PrecompactUnitaryFamily changes) :
    TotallyBounded (inputs p w N B changes) := by
  have hF := (fluctuations_compact p N B).totallyBounded
  exact (hF.union (h.image_apply hF)).union
    (physicalLayerPreparation_of_families_totallyBounded w h h h isCompact_Icc
      (amplitudes_compact c B) hF hF)

theorem vacuum_mem_inputs (p : Packets x) (w : Field x) (N : ℕ) (B : ℝ≥0)
    (changes : Set (Unitary x.H x.H)) : x.o ∈ inputs p w N B changes :=
  Or.inl (Or.inl (Or.inl rfl))

theorem site_mem_inputs {p : Packets x} (w : Field x) {N : ℕ} {B : ℝ≥0}
    {changes : Set (Unitary x.H x.H)} {r : ℝ} (hr : r ∈ Icc (-(B : ℝ)) B)
    {f : Label} (hf : f ∈ labels c B)
    {v a : x.H.E} (hv : v ∈ fluctuations p N B) (ha : a ∈ fluctuations p N B)
    {i z o : Unitary x.H x.H} (hi : i ∈ changes) (hz : z ∈ changes) (ho : o ∈ changes) :
    physicalLayerJoin x r (o (z (x.θ.boundary.cut.W f (i v)))) a ∈ inputs p w N B changes :=
  Or.inr ⟨r, hr, labelVector c f, subset_closure ⟨_, hf, rfl⟩, v, hv, a, ha, i, hi, z, hz, o, ho,
    congrArg (fun u => physicalLayerJoin x r u a) (rawSoftLayerColumn_schwartz w i z o f v)⟩

/-- The same index keeps every operator of a given signed word
together. Varying it simultaneously includes all uncut products. -/
abbrev Words (U : ℕ → Set (Unitary H H)) :=
  ∀ i : ℕ, Bool → ℕ → ↥(U i)

def letter (U : ℕ → Set (Unitary H H)) (i : ℕ) (b : Bool)
    (a : Words U) (k : ℕ) : Op H :=
  unitaryOp (a i b k).val

theorem letter_bound (U : ℕ → Set (Unitary H H)) (i : ℕ) (b : Bool)
    (a : Words U) (k : ℕ) : ‖letter U i b a k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖(a i b k).val v‖ ≤ 1 * ‖v‖
  rw [(a i b k).val.norm_map, one_mul]

theorem letter_precompact {U : ℕ → Set (Unitary H H)} (h : ∀ i, PrecompactUnitaryFamily (U i))
    (i k : ℕ) (v : H.E) :
    TotallyBounded (range (fun q : Bool × Words U => letter U i q.1 q.2 k v)) := by
  refine (h i v).subset ?_
  rintro _ ⟨⟨b, a⟩, rfl⟩
  exact ⟨(a i b k).val, (a i b k).property, rfl⟩

/-- Inclusion of any particular signed prefix, with the final cut
as well as each internal one. -/
theorem prefix_mem (x : Realized c) {U : ℕ → Set (Unitary x.H x.H)}
    (K : Bool → Set x.H.E) {i k n : ℕ} (hk : k ≤ n)
    (a : Words U) (b : Bool) {v : x.H.E} (hv : v ∈ K b) :
    compressedContinuationPrefix x i (letter U i) b a k v ∈
      signedContinuationList (x := x) i n (letter U i) K :=
  ⟨b, a, k, v, hk, hv, rfl⟩

end QG.Scalar.Integration.RegisteredContinuation
