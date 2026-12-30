import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
import QG.Scalar.Integration.Emission.RegisteredOrderedSupport

/-! Identify the complement of the physical clock tags with precisely
the residual indices in the ordered sample, also after relabelling. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView Canonical.EmissionSpace
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ReadsTT ScalarClockBand)
open private Witness prefixClock sample_witness_admitted
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
open private splitCoordinates insert_splitCoordinates
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {s : IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} {A : Chart s μ shape}

theorem clock_count {N : ℕ} {k : Shell N} {σ : Spins N} (h : Occupied A c k σ) :
    goodClock c (r s.1) k σ := by
  obtain ⟨i, l, a, _, hleg, hscalar, hset⟩ := h
  let I := clockParticles c (r s.1) k σ
  have idx (z : Fin N) : z ∈ I ↔ z ∈ range i ∨ l = some z := Set.ext_iff.mp hset z
  have hsc (z : Fin N) (hz : l = some z) : σ z = sc := by
    subst l
    exact hscalar.1
  have htt : I.filter (fun z => σ z ≠ sc) = Finset.univ.map i := by
    ext z
    rw [Finset.mem_filter, idx, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, rfl⟩ | hl, hne⟩
      · exact ⟨j, Finset.mem_univ _, rfl⟩
      · exact (hne (hsc z hl)).elim
    · rintro ⟨j, _, rfl⟩
      exact ⟨Or.inl ⟨j, rfl⟩, (hleg j).1⟩
  have hsingle (z : Fin N) (hz : z ∈ I.filter fun p => σ p = sc) : l = some z := by
    obtain ⟨hz, hs⟩ := Finset.mem_filter.mp hz
    rcases (idx z).mp hz with ⟨j, rfl⟩ | hl
    · exact ((hleg j).1 hs).elim
    · exact hl
  change (I.filter (fun z => σ z ≠ sc)).card = 16 ∧ (I.filter (fun z => σ z = sc)).card ≤ 1
  refine ⟨by rw [htt, Finset.card_map, Finset.card_univ, Fintype.card_fin], ?_⟩
  exact Finset.card_le_one_iff.mpr fun hi hj =>
    Option.some.inj ((hsingle _ hi).symm.trans (hsingle _ hj))

private theorem clock_prefix (hA : ReadsTT A) (hband : ScalarClockBand A)
    {odd : Bool} {n : ℕ} {p : Shell (16 + scalarCount odd + n)}
    {σ : Spins n} {t : Fin 16 → Axis × Axis}
    (hm : (splitCoordinates c odd n p).1 ∈ A.momenta '' A.domain odd)
    (ho : Occupied A c p (insertSpins odd t σ)) :
    clockParticles c (r s.1) p (insertSpins odd t σ) = prefixClock odd n := by
  obtain ⟨a, ha, he⟩ := hm
  let k := (splitCoordinates c odd n p).2
  have hp : insertMomenta c odd (A.momenta a) k = p := by
    rw [he]
    exact insert_splitCoordinates c odd n p
  obtain ⟨i, l, a', hd, htt, hl, hs⟩ := ho
  have h : Witness A c l.isSome p (insertSpins odd t σ) :=
    ⟨i, l, a', rfl, hd, htt, hl, hs⟩
  rw [← hp] at h ⊢
  exact (sample_witness_admitted A c hA hband ha k σ t h).clock

private theorem prefix_complement (odd : Bool) (n : ℕ) :
    (prefixClock odd n)ᶜ = Finset.univ.map (Fin.natAddEmb (16 + scalarCount odd)) := by
  ext i
  simp only [prefixClock, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and]
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · constructor
    · exact fun h => (h ⟨l, rfl⟩).elim
    · rintro ⟨j, hj⟩
      change Fin.natAdd (16 + scalarCount odd) j = Fin.castAdd n l at hj
      have hv : 16 + scalarCount odd + j.val = l.val := congrArg Fin.val hj
      have hlt := l.isLt
      omega
  · constructor
    · exact fun _ => ⟨j, rfl⟩
    · rintro _ ⟨l, hl⟩
      change Fin.castAdd n l = Fin.natAdd (16 + scalarCount odd) j at hl
      have hv : l.val = 16 + scalarCount odd + j.val := congrArg Fin.val hl
      have hlt := l.isLt
      omega

/-- The exact non-clock index embedding, in the original unpermuted sample. -/
theorem residual_indices (hA : ReadsTT A) (hband : ScalarClockBand A)
    {odd : Bool} {n : ℕ} {k : Shell (16 + scalarCount odd + n)}
    {σ : Spins (16 + scalarCount odd + n)}
    (π : Equiv.Perm (Fin (16 + scalarCount odd + n)))
    {j : Spins n} {t : Fin 16 → Axis × Axis}
    (hm : (splitCoordinates c odd n (k ∘ π)).1 ∈ A.momenta '' A.domain odd)
    (hσ : σ ∘ π = insertSpins odd t j)
    (ho : Occupied A c (k ∘ π) (σ ∘ π)) :
    (clockParticles c (r s.1) k σ)ᶜ =
      Finset.univ.map ((Fin.natAddEmb (16 + scalarCount odd) : Fin n ↪ _).trans π.toEmbedding) := by
  have he : (clockParticles c (r s.1) (k ∘ π) (σ ∘ π))ᶜ =
      Finset.univ.map (Fin.natAddEmb (16 + scalarCount odd)) := by
    rw [hσ] at ho ⊢
    rw [clock_prefix hA hband hm ho, prefix_complement]
  rw [← Finset.map_map, ← he]
  ext i
  obtain ⟨a, rfl⟩ := π.surjective i
  rw [Finset.mem_map]
  constructor
  · intro h
    exact ⟨a, by simpa [clockParticles] using h, rfl⟩
  · rintro ⟨b, hb, e⟩
    have hba : b = a := π.injective e
    subst b
    simpa [clockParticles] using hb

/-- The test restricted to the indices outside the clock. -/
def residualTest (c : Constants) (R : ℝ) {N : ℕ} (k : Shell N) (σ : Spins N)
    (I : Finset (Fin N)) : Prop :=
  let h := frequency c ∘ k
  ((∑ i ∈ I, h i) ∈ Icc (0.1 * R) (6 * R) ∧
    (∑ i ∈ I, rounded (h i)^2 / (1 + rounded (h i))) ≤ R^(7/10:ℝ) ∧
    (∀ i ∈ I, h i ≤ R^(9/20:ℝ)) ∧ (I.card : ℝ) ≤ R^4) ∨
  ∃ m > R^(9/10:ℝ), (I.filter fun i => σ i = sc ∧ h i ∈ Body.hardBand m).card = 8

/-- All eight hard legs are scalar. The low branch keeps its exact
rounded sum and cardinality, including at zero residual count. -/
theorem residual_test {b : Radius} {price : Body.Calibration b} {initial : ℕ} {e τ C : ℝ}
    {N n : ℕ} (k : Shell N) (σ : Spins N) (ι : Fin n ↪ Fin N)
    (ha : EmissionRest.Allowed c price s initial e τ C (k ∘ ι) (σ ∘ ι)) :
    residualTest c (r s.1) k σ (Finset.univ.map ι) := by
  rcases ha with hlow | ⟨a, _, hm, hhigh⟩
  · left
    rw [Finset.sum_map, Finset.sum_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine ⟨hlow.2.1, hlow.2.2.1, ?_, hlow.1⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hlow.2.2.2 j
  · refine Or.inr ⟨mass s a, hm, ?_⟩
    rw [Finset.filter_map, Finset.card_map]
    have hs : (Finset.univ.filter (fun i : Fin n => σ (ι i) = sc ∧
        frequency c (k (ι i)) ∈ Body.hardBand (mass s a))) =
        BodyPlacement.bandLegs c (k ∘ ι) (Body.hardBand (mass s a)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.2⟩
      · intro h
        exact ⟨hhigh.2.1 i (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
          (Finset.mem_filter.mp h).2⟩
    exact (congrArg Finset.card hs).trans hhigh.2.2.1

end QG.Scalar.Integration.RegisteredEmission
