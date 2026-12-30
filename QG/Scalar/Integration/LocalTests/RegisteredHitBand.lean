import QG.Scalar.Integration.LocalTests.RegisteredHitBound
import QG.Scalar.Integration.LocalTests.RegisteredHitLift

/-! Physical occupation and band-count cuts, tensored with the
identity on every other band. -/

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries (bandSpace bandLift)
open Canonical.RadialDelay (Bump)

open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {d : ℕ}

private abbrev hitEmbed (c : Constants) (V : Set Space3) :
    (bandSpace c V).E →L[ℂ] (base c).H.E := bandInclusion c V

/-- At most m particles in this band and at least sixteen of them
in the specified position modes. -/
def hitBand (c : Constants) (V : Set Space3) (m : ℕ) (e : Fin d → HitLeg) :
    Submodule ℂ (bandSpace c V).E where
  carrier := {v | finiteCount (base c) m (hitEmbed c V v) ∧
    ∀ n ≤ m, hitCoordMap (base c) n (hitEmbed c V v) ∈ hitOccupied e n}
  zero_mem' := by
    simp only [mem_ofPred_eq, finiteCount, map_zero]
    exact ⟨trivial, fun n _ => (hitOccupied e n).zero_mem⟩
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    constructor
    · unfold finiteCount at *
      rw [map_add, map_add, hu, hv]
    · intro n hn
      rw [map_add, map_add]
      exact (hitOccupied e n).add_mem (hu' n hn) (hv' n hn)
  smul_mem' := by
    rintro a u ⟨hu, hu'⟩
    constructor
    · unfold finiteCount at *
      rw [map_smul, map_smul, hu]
    · intro n hn
      rw [map_smul, map_smul]
      exact (hitOccupied e n).smul_mem a (hu' n hn)

theorem hitBand_closed (c : Constants) (V : Set Space3) (m : ℕ) (e : Fin d → HitLeg) :
    IsClosed (hitBand c V m e : Set (bandSpace c V).E) := by
  let U := hitEmbed c V
  let P := (base c).F.number.P (Iic (m : ℝ))
  have h : (hitBand c V m e : Set (bandSpace c V).E) =
      {v | P (U v) = U v} ∩ ⋂ n ≤ m, (hitCoordMap (base c) n ∘ U) ⁻¹'
        (hitOccupied e n : Set (HitTuple n)) := by
    ext v
    change (_ ∧ ∀ n ≤ m, hitCoordMap (base c) n (U v) ∈ hitOccupied e n) ↔ _
    simp only [mem_inter_iff, mem_iInter, mem_preimage]
    rfl
  rw [h]
  exact (isClosed_eq (P.continuous.comp U.continuous) U.continuous).inter
    (isClosed_iInter fun n => isClosed_iInter fun _ =>
      (Submodule.isClosed_topologicalClosure _).preimage
        ((hitCoordMap (base c) n).continuous.comp U.continuous))

/-- The two occupation restrictions on the tested band only. -/
def hitProjection (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (m : ℕ) (e : Fin d → HitLeg) : Op completedHilbert :=
  letI : CompleteSpace (hitBand c V m e) := (hitBand_closed c V m e).completeSpace_coe
  bandLift c hV (hitBand c V m e).starProjection

/-- `sp:I:qu:hit` · Hit estimate in operator norm. The threshold is uniform in the band,
the chosen frame and all exterior occupations. -/
theorem nearbyLift_hit (c : Constants) (g : Bump) (m d : ℕ)
    {K : Set HitLeg} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ {V : Set Space3} (hV : MeasurableSet V)
      (e : Fin d → HitLeg), Orthonormal ℂ e → (∀ j, e j ∈ K) →
      ‖(1 - nearbyLift c hV g D) * hitProjection c hV m e‖ ≤ ε := by
  have h : ∀ᶠ D : ℝ in atTop, ∀ n ≤ m, ∀ e : Fin d → HitLeg, Orthonormal ℂ e →
      (∀ j, e j ∈ K) → ∀ u ∈ hitOccupied e n, ‖hitError c g n D u‖ ≤ ε * ‖u‖ :=
    (eventually_all_finite (finite_Iic m)).mpr (fun n _ => hitOccupied_bound c g n d hK he)
  filter_upwards [h] with D hD V hV e ho hMem
  let : CompleteSpace (hitBand c V m e) := (hitBand_closed c V m e).completeSpace_coe
  apply hitCompression_lift c hV g D (hitBand c V m e) he.le
  intro v hv
  refine (hitCompression_band c V g D v).trans ?_
  exact hitCompression (base c) g D he.le _ hv.1 (fun n hn =>
    hD n hn e ho hMem _ (hv.2 n hn))

end QG.Scalar.Integration.RegisteredNearby
