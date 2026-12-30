import QG.Scalar.Measurements.Stations.AngularModes.StationAngularColumn
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

/-! Patch and energy admission for separated odd angular profiles. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond angularRead patch)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

/-- The separated potential has only an odd component. -/
noncomputable def stationOddPotential (g : Function3) (f : ℝ → ℝ) (s : Species) (p : Four) : ℝ :=
  if s = .odd then f p.1 * g p.2 else 0

theorem stationOddPotential_supported {I : Set ℝ} {O : Disk} {g : Function3} {f : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgo : tsupport g ⊆ O.region)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfi : tsupport f ⊆ I) :
    supportedPotential I O (stationOddPotential g f) := by
  intro s
  by_cases hs : s = .odd
  · have he : stationOddPotential g f s = fun p : Four => f p.1 * g p.2 := by
      funext p
      simp [stationOddPotential, hs]
    rw [he]
    have hC : ContDiff ℝ ∞ (fun p : Four => f p.1 * g p.2) :=
      (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
    have hS : tsupport (fun p : Four => f p.1 * g p.2) ⊆ tsupport f ×ˢ tsupport g := by
      refine closure_minimal ?_ ((isClosed_tsupport f).prod (isClosed_tsupport g))
      intro p hp
      constructor
      · by_contra hn
        exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])
      · by_contra hn
        exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])
    exact ⟨fun m => hC.of_le (by simp),
      (hfc.prod hgc).of_isClosed_subset isClosed_closure hS, hS.trans (Set.prod_mono hfi hgo)⟩
  · have he : stationOddPotential g f s = 0 := by
      funext p
      simp [stationOddPotential, hs]
    rw [he]
    exact ⟨fun _ => contDiff_const, by simp [HasCompactSupport], by simp⟩

/-- The angular read separates into the odd angular column and the affine profile. -/
theorem stationOddColumn_read (H : Harmonics) (D : Diamond e b z) (g : Function3) (f : ℝ → ℝ) :
    angularRead H D (stationOddPotential g f) = stationColumnProfile (stationOddColumn H g) f := by
  funext j t
  by_cases hj : j.type = .odd
  · have hd : ¬ j.degree < 2 := not_lt_of_ge (j.high (by simp [hj]))
    have hread :
        readScalar H j (fun v => stationOddPotential g f j.type (t,v)) =
          f t * readScalar H j g := by
      simp [stationOddPotential, hj, readScalar, mul_assoc, integral_const_mul]
    unfold QG.Canonical.Null.angularRead
    simp only [hd, ↓reduceIte]
    rw [hread]
    simp [stationColumnProfile, stationOddColumn, hj]
    ring
  · simp [QG.Canonical.Null.angularRead, stationOddPotential, stationColumnProfile,
      stationOddColumn, hj, readScalar]

/-- A supported separated odd column lies in the angular patch and the energy domain. -/
theorem stationOddColumn_patch (D : Diamond e b z) (positive : Bool) {I : Set ℝ} {O : Disk}
    (hI : closure I ⊆ Set.Ioo 0 D.B) {g : Function3} {f : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgo : tsupport g ⊆ O.region)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfi : tsupport f ⊆ I) :
    let F := stationColumnProfile (stationOddColumn Barriers.modes g) f
    F ∈ patch Barriers.modes D I O ∧ energyDomain positive D.B F ∧ ∀ j, j.type ≠ .odd → F j = 0 := by
  intro F
  have ha := stationOddPotential_supported hg hgc hgo hf hfc hfi
  have hread : angularRead Barriers.modes D (stationOddPotential g f) = F :=
    stationOddColumn_read _ D g f
  have hF := QG.Scalar.Laboratory.angularRead_energyDomain_supportedPotential D positive hI ha
  rw [hread] at hF
  refine ⟨⟨hF.1, fun ε hε => ⟨stationOddPotential g f, ha, ?_⟩⟩, hF, ?_⟩
  · rw [hread, sub_self]
    simpa [halfSq] using (ENNReal.ofReal_pos.mpr hε)
  · intro j hj
    funext t
    simp [F, stationColumnProfile, stationOddColumn, hj]

end QG.Scalar.Measurements.Stations
