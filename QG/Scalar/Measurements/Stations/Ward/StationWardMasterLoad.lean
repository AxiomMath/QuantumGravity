import QG.Scalar.Measurements.Stations.Ward.StationWardMoveTests
import QG.Scalar.Measurements.Stations.Ward.StationWardLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardLoadedNorm

/-! The cutoff paths of the literal Green master waves control the strip costs. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationPolarMode_exists from QG.Scalar.Measurements.Stations.Ward.StationModePairs
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ}

theorem StationRankCone.MasterRead.regularRepresentative
    {C : StationRankCone D B θ u v H} {f : Amp} {Z : ModeIndex → QuotientPoint → ℝ}
    (h : C.MasterRead f Z) (j : ModeIndex) : ∃ W : QuotientPoint → ℝ,
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 → ContDiffAt ℝ 1 W q) ∧
      (∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 W (t,0) ∧ W (t,0) = 0) ∧
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 → W q = Z j q) := by
  obtain ⟨_, _, J, R, A, hR, hA, _, G, hZ⟩ := h
  obtain ⟨Y, hY⟩ := C.wardField hR hA G
  by_cases hj : j.type = .odd ∨ j.degree < 2
  · have hField := (Y.ordinary j hj).1
    refine ⟨Y.scalar j, ?_, ?_, ?_⟩
    · intro q ht hb hr
      exact (hField.regular q ht hb hr).of_le (by decide)
    · intro t ht
      simpa only [stationWaveTime_zero] using hField.axis t ht 0 le_rfl
    · intro q ht hb hr
      rw [hZ]
      exact (hY q ht hb hr).1 j hj
  · obtain ⟨hType, hDegree⟩ := not_or.mp hj
    let m : StationPolarIndex := ⟨⟨j.degree, Nat.le_of_not_gt hDegree⟩, j.component⟩
    obtain ⟨i, hi⟩ := stationPolarMode_exists j hType m.1.property
    have hIndex : seedMasterHighPair m.1.property m.2 i = j := hi
    have hField := (Y.coupled m).1
    refine ⟨fun q => Y.polar m q i, ?_, ?_, ?_⟩
    · intro q ht hb hr
      exact contDiffAt_pi.mp ((hField.wave q ht hb hr).1.of_le (by decide)) i
    · intro t ht
      obtain ⟨hRegular, hZero⟩ := hField.axis t ht
      exact ⟨contDiffAt_pi.mp hRegular i, congrFun hZero i⟩
    · intro q ht hb hr
      rw [hZ, ← hIndex]
      exact (hY q ht hb hr).2 m i

theorem StationRankCone.MasterRead.loaded
    {C : StationRankCone D B θ u v H} {f : Amp} {Z : ModeIndex → QuotientPoint → ℝ}
    (h : C.MasterRead f Z) {s l t r d T : ℝ} (U : StationWardStrip s l t r d b)
    (hl : l ≤ T) (hT : T < b) {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (one : ∀ q ∈ Icc s l ×ˢ Icc (0:ℝ) d, ψ =ᶠ[𝓝 q] (fun _ => 1)) :
    ∃ P V : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ),
      (∀ j, Continuous (P j)) ∧ (∀ j, Continuous (V j)) ∧
      (∀ j t, HasDerivAt (P j) (V j t) t) ∧ (∀ j, P j 0 = 0 ∧ P j T = 0) ∧
      (∀ j t, ⇑(P j t) =ᵐ[volume] fun x => stationWaveLoad ψ (Z j) (t,x)) ∧
      ∀ j,
        (∫ t in s..l, ∫ x in (0:ℝ)..d, (Z j (t,x))^2 + (angularSliceDeriv (Z j) (t,x))^2) ≤
          (∫ t in (0:ℝ)..T, ‖P j t‖^2 + ‖V j t‖^2) ∧
        (∫ t in s..l, ∫ x in (0:ℝ)..r, (Z j (t,x))^2) ≤ (∫ t in (0:ℝ)..T, ‖P j t‖^2) := by
  have hPath (j : ModeIndex) : ∃ P V : ℝ → Lp ℝ 2 (volume : Measure ℝ),
      Continuous P ∧ Continuous V ∧ (∀ t, HasDerivAt P (V t) t) ∧ (P 0 = 0 ∧ P T = 0) ∧
      (∀ t, ⇑(P t) =ᵐ[volume] fun x => stationWaveLoad ψ (Z j) (t,x)) ∧
      ((∫ t in s..l, ∫ x in (0:ℝ)..d, (Z j (t,x))^2 + (angularSliceDeriv (Z j) (t,x))^2) ≤
        (∫ t in (0:ℝ)..T, ‖P t‖^2 + ‖V t‖^2) ∧
      (∫ t in s..l, ∫ x in (0:ℝ)..r, (Z j (t,x))^2) ≤ (∫ t in (0:ℝ)..T, ‖P t‖^2)) := by
    obtain ⟨W, hPositive, hAxis, hMatch⟩ := h.regularRepresentative j
    have hRegular (q : QuotientPoint) (ht : 0 ≤ q.1) (hb : q.1+q.2 ≤ b) (hr : 0 ≤ q.2) :
        ContDiffAt ℝ 1 W q := by
      rcases q with ⟨u₀,v₀⟩
      rcases hr.eq_or_lt with hz | hp
      · change 0 = v₀ at hz
        subst v₀
        exact (hAxis u₀ ⟨ht, by simpa only [add_zero] using hb⟩).1
      · exact hPositive (u₀,v₀) ht hb hp
    obtain ⟨P, V, hP, hV, hDeriv, hP₀, hPT, hLoad, _, hOne⟩ :=
      stationWardLoad hT cut hRegular (fun t ht => (hAxis t ht).2) hMatch
    have hCost {δ : ℝ} (hδ : 0 < δ) (hδd : δ ≤ d) :=
      stationWardLoadedNorm U.start U.window hl hδ
        (W := W) (Z := Z j)
        (fun q hq => hRegular q (U.start.le.trans hq.1.1)
          (by linarith only [hq.1.2, hq.2.2, hδd, U.cone]) hq.2.1)
        (fun t ht x hx => hMatch (t,x) (U.start.le.trans ht.1.le)
          (by linarith only [ht.2.le, hx.2.le, hδd, U.cone]) hx.1)
        hP hV (fun t ht => (hOne t).mono fun x hx hxδ =>
          hx hxδ.1 (one (t,x) ⟨ht,hxδ.1.le,hxδ.2.trans hδd⟩))
    obtain ⟨_, _, hrd, _, _, hr, hd⟩ := U.geometry
    exact ⟨P, V, hP, hV, hDeriv, ⟨hP₀,hPT⟩, hLoad, (hCost hd le_rfl).1, (hCost hr hrd.le).2⟩
  choose P V hP hV hDeriv hEnd hLoad hCost using hPath
  exact ⟨P, V, hP, hV, hDeriv, hEnd, hLoad, hCost⟩

end QG.Scalar.Measurements.Stations
