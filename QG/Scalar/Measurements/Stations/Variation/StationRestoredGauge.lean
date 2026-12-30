import QG.Scalar.Measurements.Stations.Variation.StationRestoredSlots
import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingDecay

/-! Translate the smooth decaying restoration vector back to the physical slab. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label}

open Bornology ScalarModel.Null Canonical.Null
open private faceTimeTranslate_smooth d4_translate from QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTranslation
open private strip_dates from QG.Scalar.Measurements.Stations.Optics.StripGreen

/-- The sign is the one in NullData. Decay is only needed on the equator. -/
def StationRestoredGauge (D : Diamond e b z) (h : Source) : Prop :=
  ∃ X : Four → Four, ContDiffOn ℝ ∞ X (Prod.fst ⁻¹' D.slab) ∧
    Tendsto (fun y => X (0,y)) (cobounded Space3) (𝓝 0) ∧
    ∀ p : Four, p.1 ∈ D.slab → h.1 p = lie D.g X p ∧ h.2 p = fderiv ℝ D.field p (X p)

private theorem lie_translate {p : Four} {g g' : Metric4} (X : Four → Four)
    (hg : g =ᶠ[𝓝 p] g' ∘ faceTimeTranslate τ) :
    lie g (X ∘ faceTimeTranslate τ) p = lie g' X (faceTimeTranslate τ p) := by
  have hd (i j : Index) (k : Index) :
      d4 (fun q => g q i j) k p = d4 (fun q => g' q i j) k (faceTimeTranslate τ p) := by
    have h : (fun q => g q i j) =ᶠ[𝓝 p] (fun q => g' (faceTimeTranslate τ q) i j) :=
      hg.mono (fun q hq => congrArg (fun A : Tensor => A i j) hq)
    rw [← d4_translate τ (fun q => g' q i j) k p]
    exact congrArg (fun A : Four →L[ℝ] ℝ => A (unit4 k)) h.fderiv_eq
  ext i j
  simp only [lie, Matrix.of_apply, Function.comp_apply, hg.eq_of_nhds, hd]
  apply Finset.sum_congr rfl
  intro k _
  rw [d4_translate τ (fun q => at4 (X q) k) i p, d4_translate τ (fun q => at4 (X q) k) j p]

theorem stationRestored_translate (D : Diamond e b z) (hτ : 0 < τ)
    (hSlab : D.slab = Ioo (-τ) τ) (hd : Canonical.Regular e (stripHistory z τ))
    {R A : Source} {u : ℝ → Potential 2} :
    let d := stripHistory z τ
    let I := ScalarModel.interior d 1
    let g := Canonical.waitMetric e d 1
    let φ := Canonical.waitScalar e d 1
    let Y := wait_flatGaugeCorrectionVector e d 1 u
    let W := movePoints g φ (R-A) Y
    ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2)) (I ×ˢ univ) →
    (∀ t ∈ I, ∀ r, W.1 (t,r) = 0 ∧ W.2 (t,r) = 0) →
    StationRestoredGauge D (faceTranslateSource τ A - faceTranslateSource τ R) := by
  intro d I g φ Y W hu hw
  have hi : 1 < d.length := by simp [d,stripHistory]
  let T := faceTimeTranslate τ
  have ht (p : Four) (hp : p.1 ∈ D.slab) : (T p).1 ∈ I := by
    rw [hSlab, ← (strip_dates z hτ).2] at hp
    exact hp
  have hT : MapsTo T (Prod.fst ⁻¹' D.slab) (I ×ˢ univ) :=
    fun p hp => ⟨ht p hp,mem_univ _⟩
  refine ⟨Y ∘ T,(wait_flatGaugeCorrectionVector_smooth e hd hi hu).comp
    (faceTimeTranslate_smooth τ ∞).contDiffOn hT,?_,?_⟩
  · have ht₀ : τ ∈ I := by
      rw [show I = Ioo 0 (2*τ) from stripHistory_interior z hτ]
      exact ⟨hτ,by linarith⟩
    have ht' (y : Space3) : T (0,y) = (τ,y) := by ext <;> simp [T]
    simp only [Function.comp_apply,ht']
    exact wait_flatGaugeCorrectionVector_tendsto_cobounded e hd hi ht₀ u
  intro p hp
  obtain ⟨hg,hφ⟩ := stripHistory_fields D hτ hd
  have hid (q : Four) : faceTimeTranslate (-τ) (T q) = q := by ext <;> simp [T]
  have hn := (D.regular.1.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))).mem_nhds hp
  have hg' : D.g =ᶠ[𝓝 p] g ∘ T := by
    filter_upwards [hn] with q hq
    exact (congrArg D.g (hid q)).symm.trans (hg (x := T q) (ht q hq)).symm
  have hφ' : D.field =ᶠ[𝓝 p] φ ∘ T := by
    filter_upwards [hn] with q hq
    exact (congrArg D.field (hid q)).symm.trans (hφ (x := T q) (ht q hq)).symm
  have he : fderiv ℝ D.field p = fderiv ℝ φ (T p) := by
    rw [hφ'.fderiv_eq]
    exact fderiv_comp_add_right (τ,(0:Space3))
  obtain ⟨hm,hs⟩ := hw _ (ht p hp) (T p).2
  change R.1 (T p) - A.1 (T p) + lie g Y (T p) = 0 at hm
  change R.2 (T p) - A.2 (T p) + fderiv ℝ φ (T p) (Y (T p)) = 0 at hs
  rw [lie_translate Y hg',he]
  rw [← neg_sub (A.1 (T p)), neg_add_eq_zero] at hm
  rw [← neg_sub (A.2 (T p)), neg_add_eq_zero] at hs
  exact ⟨hm,hs⟩

end QG.Scalar.Measurements.Stations
