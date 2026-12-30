import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingCentreCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads

/-! Literal filling and marker reads of the masked Bose product. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalFillingJoinReads

open BandFockProduct (InRegion SplitTest join join_support)
open LargeBodyReads (FillingTest)
open BodyPlacement (bandLegs bandMomentum nearestScale markerBand)
open private band_full band_empty from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

private theorem splitSum {u v n : ℕ} (e : Fin u ⊕ Fin v ≃ Fin n)
    {E : Type*} [AddCommMonoid E] (f : Fin n → E) :
    ∑ j, f j = (∑ j, f (e (.inl j))) + ∑ j, f (e (.inr j)) := by
  rw [← Equiv.sum_comp e f]
  simp only [Fintype.sum_sum_type]

private theorem splitReads {u v n : ℕ} (e : Fin u ⊕ Fin v ≃ Fin n) (k : Shell n)
    (I : Set ℝ) :
    let L : Shell u := fun j => k (e (.inl j))
    let T : Shell v := fun j => k (e (.inr j))
    (bandLegs c k I).card = (bandLegs c L I).card + (bandLegs c T I).card ∧
    Body.bandSum c k I = Body.bandSum c L I + Body.bandSum c T I ∧
    bandMomentum c k I = bandMomentum c L I + bandMomentum c T I := by
  dsimp only
  constructor
  · simpa only [bandLegs, Finset.sum_filter, Finset.card_eq_sum_ones] using
      splitSum e (fun i => if frequency c (k i) ∈ I then (1 : ℕ) else 0)
  constructor
  · exact splitSum e (fun i => if frequency c (k i) ∈ I then frequency c (k i) else 0)
  · simp only [bandMomentum, bandLegs, Finset.sum_filter, ← smul_add]
    exact congrArg (c.length • ·) (splitSum e (fun i => if frequency c (k i) ∈ I then k i else 0))

/-- The attained pure filling retains its exact Bose occupation.
The cut is in the combined momentum and leaves this predicate fixed. -/
def Fill (m τ C : ℝ) (degree n : ℕ) (k : Shell n) : Prop :=
  n = degree ∧ (∀ i, frequency c (k i) ∈ Body.filling (nearestScale m)) ∧
    ‖Body.momentum c k‖ +
      |Body.energy c k - (m / Body.kappa p true) ^ (8 / 3 : ℝ) / nearestScale m| ≤
    C * m ^ (-1 + 2 * τ)

def Marker (m τ C : ℝ) (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  n = 3 ∧ (∀ i, frequency c (k i) ∈ markerBand (nearestScale m) ∧ σ i = sc) ∧
    ‖Body.momentum c k‖ ≤ C * nearestScale m ^ (-1 + τ)

theorem split_fill {m τ C : ℝ} {degree n : ℕ} {k : Shell n} {σ : Spins n}
    (hSep : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)))
    (hCount : (degree : ℝ) + 3 ≤ C * m ^ 2)
    (h : SplitTest (fun u l _ => Fill (c := c) p m τ C degree u l) (Marker (c := c) m τ C) n k σ) :
    FillingTest c p m τ C n k σ := by
  obtain ⟨u, v, e, hFill, hMarker⟩ := h
  let L : Shell u := fun j => k (e (.inl j))
  let T : Shell v := fun j => k (e (.inr j))
  let F := Body.filling (nearestScale m)
  let M := markerBand (nearestScale m)
  change Fill (c := c) p m τ C degree u L at hFill
  change Marker (c := c) m τ C v T (fun j => σ (e (.inr j))) at hMarker
  obtain ⟨hu, hF, hFbound⟩ := hFill
  obtain ⟨hv, hT, hTbound⟩ := hMarker
  have hFfull := band_full (I := F) hF
  have hMfull := band_full (I := M) (fun i => (hT i).1)
  have hFempty := band_empty (I := F) (fun i => Set.disjoint_right.mp hSep (hT i).1)
  have hMempty := band_empty (I := M) (fun i => Set.disjoint_left.mp hSep (hF i))
  have hFsum := splitReads (c := c) e k F
  have hMsum := splitReads (c := c) e k M
  have hNat : n = degree + 3 := by
    have hs := Fintype.card_congr e
    simpa only [Fintype.card_sum, Fintype.card_fin, hu, hv] using hs.symm
  refine ⟨?_, Or.inl ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact Or.inl (hF a)
    · exact Or.inr (hT a)
  · change (bandLegs c k M).card = 3
    rw [hMsum.1, hMempty.1, hMfull.1, zero_add, hv]
  · simpa only [hNat, Nat.cast_add, Nat.cast_ofNat] using hCount
  · change ‖bandMomentum c k M‖ ≤ _
    rw [hMsum.2.2, hMempty.2.2, hMfull.2.2, zero_add]
    exact hTbound
  · change ‖bandMomentum c k F‖ + |Body.bandSum c k F - _| ≤ _
    rw [hFsum.2.1, hFsum.2.2, hFfull.2.1, hFfull.2.2, hFempty.2.1, hFempty.2.2, add_zero, add_zero]
    exact hFbound

/-- Coherent inputs are kept on their original filling and marker
blocks through the common total-momentum cut. -/
theorem cut_join_filling_support {m τ C σ₀ : ℝ} {degree : ℕ}
    {V : Set Space3} (hV : MeasurableSet V) {f T : x.H.E}
    (hf : InRegion x Vᶜ f) (hT : InRegion x V T)
    (hFill : BodyPlacement.Supported x f (fun u l _ => Fill (c := c) p m τ C degree u l))
    (hMarker : BodyPlacement.Supported x T (Marker (c := c) m τ C))
    (hSep : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)))
    (hCount : (degree : ℝ) + 3 ≤ C * m ^ 2) (hcut : 0 < σ₀) :
    BodyPlacement.Supported x (PhysicalFillingCentreCut.cut x σ₀ (join hV hf hT))
      (fun n k σ => FillingTest c p m τ C n k σ ∧ ‖Body.momentum c k‖ < σ₀) := by
  have h := PhysicalFillingCentreCut.cut_supported x hcut (join_support hV hf hT hFill hMarker)
  intro n
  exact (h n).mono fun _ hk σ hσ =>
    ⟨split_fill p hSep hCount (hk σ hσ).1, (hk σ hσ).2⟩

end QG.Scalar.Microscopic.PhysicalFillingJoinReads
