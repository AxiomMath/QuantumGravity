import QG.Scalar.Measurements.Stations.Ward.StationWardAdvanced
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Ward.StationWardPolynomial

/-! The advanced solution for each loaded quadrature. -/

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.loadedForce (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {T h : ℝ} (hh : 0 < h) (hb : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (J : Finset ModeIndex) (w : ModeIndex → QuotientPoint → ℂ)
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (axis : ∀ j t, (t,(0:ℝ)) ∉ tsupport (w j))
    (off : ∀ j ∉ J, w j = 0)
    (P : ℂ → ℝ) (hp : P ∈ ({Complex.re,Complex.im} : Set (ℂ → ℝ))) :
    let f := fun j => stationWaveLoad ψ (P ∘ w j)
    Nonempty (StationWardAdvanced C h f) ∧
    (∀ j, ContDiff ℝ 1 (f j)) ∧
    (∀ j, ∀ q ∈ tsupport (f j), 0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b) ∧
    ∀ j ∉ J, f j = 0 := by
  intro f
  have hCases : P = Complex.re ∨ P = Complex.im := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp
  have hP0 : P 0 = 0 := by rcases hCases with rfl | rfl <;> simp
  have hPDiff : ContDiff ℝ ∞ P := by
    rcases hCases with rfl | rfl
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
  have hLoad (j : ModeIndex) := cut.load (hPDiff.comp (hw j))
    (fun t ht => axis j t (tsupport_comp_subset hP0 (w j) ht))
  refine ⟨?_, fun j => (hLoad j).1.of_le (by simp), ?_, ?_⟩
  · refine R.wardAdvanced hθ C hh hb f
      (fun j => ⟨(hLoad j).1.of_le (by simp), (hLoad j).2.1⟩) ?_ ?_
    · intro j q hq
      exact ite_eq_right hq.not_gt
    · intro j q hq
      exact image_eq_zero_of_notMem_tsupport fun hq' => hq.not_gt ((hLoad j).2.2 q hq').2.2.2
  · intro j q hq
    obtain ⟨ht, hT, hr, hh'⟩ := (hLoad j).2.2 q hq
    exact ⟨ht, hT, hr, hh'.trans hb⟩
  · intro j hj
    funext q
    simp only [f, stationWaveLoad, Function.comp_apply, off j hj, Pi.zero_apply, hP0,
      mul_zero, ite_self]

end QG.Scalar.Measurements.Stations
