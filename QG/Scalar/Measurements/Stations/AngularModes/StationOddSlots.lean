import QG.Scalar.Measurements.Stations.AngularModes.StationOddMenu

/-! Physical station slots for one full angular menu and ordered list of affine rows. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.Null
open QG.Canonical.Stations QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {χ : Test} {b : ℝ} {N : ℕ} {k : Scale N} {P : Prior e χ b Barriers.modes}
  {A : Layout k} (M : StationOddMenu k P.disks)

theorem StationOddMenu.admitted (θ : P.box) (i : Fin k.cols × Fin k.s × Fin 5)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ P.layer.range) :
    let Y := stationColumnProfile (M.column i) f
    Y ∈ patch Barriers.modes (P.D θ.val) P.layer.range (P.disks i.2.2) ∧
      energyDomain true (P.D θ.val).B Y ∧ ∀ j, j.type ≠ .odd → Y j = 0 := by
  have hI := P.interior θ.val θ.property
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport f)
    (hs.trans (subset_closure.trans (hI.trans Ioo_subset_Icc_self)))
  have hg := M.supported i.2.2 (i.1,i.2.1)
  exact stationOddColumn_patch (P.D θ.val) true hI hg.1 hg.2.1 hg.2.2 hf hc hs

private theorem stationMix_inside {ρ : Type} [Fintype ρ] {I : Set ℝ} {f : ρ → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ I) (a : ρ → ℝ) :
    ContDiff ℝ ∞ (fun t => ∑ i, a i * f i t) ∧ tsupport (fun t => ∑ i, a i * f i t) ⊆ I := by
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (hf i).1),?_⟩
  have h : tsupport (fun t => ∑ i, a i * f i t) ⊆ ⋃ i, tsupport (f i) := by
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    intro t ht
    by_contra he
    exact ht (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun hi => he (mem_iUnion.mpr ⟨i,hi⟩))))
  exact h.trans (iUnion_subset fun i => (hf i).2)

variable (f : P.box → Fin A.rows → Bool → ℝ → ℝ)
  (hf : ∀ θ i s, ContDiff ℝ ∞ (f θ i s) ∧ tsupport (f θ i s) ⊆ P.layer.range)

include hf in
theorem StationOddMenu.row_admitted (θ : P.box) (i : A.Ports) (s : Bool) :
    let Y := M.row (A := A) (f θ) i s
    Y ∈ patch Barriers.modes (P.D θ.val) P.layer.range (P.disks i.2.2) ∧
      energyDomain true (P.D θ.val).B Y ∧ ∀ j, j.type ≠ .odd → Y j = 0 :=
  M.admitted θ (i.1.2,i.2) (hf θ i.1.1 s).1 (hf θ i.1.1 s).2

include hf in
theorem StationOddMenu.mixed_admitted (θ : P.box) (i : k.Ports) (s : Bool) :
    let Y := A.selected (fun j => M.row (A := A) (f θ) j s) i
    Y ∈ patch Barriers.modes (P.D θ.val) P.layer.range (P.disks i.2.2) ∧
      energyDomain true (P.D θ.val).B Y ∧ ∀ j, j.type ≠ .odd → Y j = 0 := by
  rw [M.selected]
  have h := stationMix_inside (fun j => hf θ j s)
    (fun r => A.mixing i.2.1 i.2.2 r (A.select i.1.1))
  exact M.admitted θ (i.1.2,i.2) h.1 h.2

/-- The raw and selected lists use the same menu, radial family and
layout. The dates include the unselected rows. -/
def StationOddMenu.slots (hf : ∀ θ i s, ContDiff ℝ ∞ (f θ i s) ∧ tsupport (f θ i s) ⊆ P.layer.range)
    (t : Fin A.rows → ℝ) (ht : ∀ i, t i ∈ Ioo 0 P.time) (ho : StrictMono t) : Slots P k where
  layout := A
  rowSample θ := M.row (A := A) (f θ)
  rowShape θ i s := by
    have h := M.row_admitted (A := A) f hf θ i s
    exact ⟨h.1,h.2.2⟩
  sample θ i s := A.selected (fun j => M.row (A := A) (f θ) j s) i
  mixed _ _ _ := rfl
  shape θ i s := by
    have h := M.mixed_admitted (A := A) f hf θ i s
    exact ⟨h.1,h.2.2⟩
  date := t
  reserved := ht
  ordered := ho

end QG.Scalar.Measurements.Stations
