import QG.Scalar.Geometry.Dirichlet.Weighted
import QG.Canonical.SmallBranch
import QG.Canonical.CarrierLabels
import QG.Geometry.Hamiltonian.MomentumL2

/-! The weighted constraints and multipliers lie in the canonical small auxiliary class. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024

private theorem derivative_toSob {s d : ℕ} (a : List Axis) (ha : a.length ≤ s)
    (hd : 1 ≤ d + a.length) :
    ∃ D : Sob (s+1) d →L[ℝ] Sob 1 1, ∀ u,
      ⇑(sobValue 0 1 (D u)) = spatialDerivative (sobValue s d u) a := by
  induction a using List.reverseRecOn generalizing s d with
  | nil =>
    have h : 1 ≤ d := by simpa using hd
    exact ⟨forgetOrder (s+1) d 1 1, fun u => sobValue_forget (Nat.zero_le s) h u⟩
  | append_singleton a i ih =>
    cases s with
    | zero => simp at ha
    | succ s =>
      have ha' : a.length ≤ s := by simpa using ha
      have hd' : 1 ≤ d+1 + a.length := by omega
      obtain ⟨D, hD⟩ := ih ha' hd'
      refine ⟨D ∘L sobDeriv (s+1) d i, fun u => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hD]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil, sobValue_deriv]

private def weightedReadAux (p : Unknown 5 × Unknown 5) : Aux :=
  Energy.aux (readPotential p.1) (readPotential p.2)

private theorem auxField_sob (i : Fin 8) :
    ∃ D : (Unknown 5 × Unknown 5) →L[ℝ] Sob 8 0, ∀ a,
      ⇑(sobValue 7 0 (D a)) = (auxFields (weightedReadAux a))[i.val]?.getD 0 := by
  let P : (Unknown 5 × Unknown 5) →L[ℝ] Unknown 5 := ContinuousLinearMap.fst ℝ _ _
  let M : (Unknown 5 × Unknown 5) →L[ℝ] Unknown 5 := ContinuousLinearMap.snd ℝ _ _
  let U : Unknown 5 →L[ℝ] Sob 8 0 := ContinuousLinearMap.fst ℝ _ _
  let Y (j : Axis) : Unknown 5 →L[ℝ] Sob 8 0 :=
    ContinuousLinearMap.proj j ∘L ContinuousLinearMap.snd ℝ _ _
  fin_cases i
  · exact ⟨U ∘L P, fun _ => rfl⟩
  · exact ⟨U ∘L M, fun _ => rfl⟩
  · exact ⟨Y 0 ∘L P, fun _ => rfl⟩
  · exact ⟨Y 1 ∘L P, fun _ => rfl⟩
  · exact ⟨Y 2 ∘L P, fun _ => rfl⟩
  · exact ⟨Y 0 ∘L M, fun _ => rfl⟩
  · exact ⟨Y 1 ∘L M, fun _ => rfl⟩
  · exact ⟨Y 2 ∘L M, fun _ => rfl⟩

private theorem auxDerivative_L2 (p : SmallBranch.AuxCoordinate) :
    ∃ D : (Unknown 5 × Unknown 5) →L[ℝ] Lp ℝ 2 (volume : Measure Space3), ∀ a,
      (D a : Function3) =ᵐ[volume] SmallBranch.derivative (weightedReadAux a) p := by
  let a := List.ofFn p.2.2
  have ha : a.length ≤ 7 := by simp only [a, List.length_ofFn]; omega
  have hd : 1 ≤ 0 + a.length := by simp [a]
  obtain ⟨P, hP⟩ := auxField_sob p.1
  obtain ⟨D, hD⟩ := derivative_toSob a ha hd
  refine ⟨sobL2 0 ∘L (D ∘L P), fun u => ?_⟩
  change ((sobMemL2 (D (P u))).toLp _ : Function3) =ᵐ[volume] _
  rw [SmallBranch.derivative, ← hP u, ← hD]
  exact (sobMemL2 (D (P u))).coeFn_toLp

/-- Continuous linear embedding of the eight weighted corrections into their
canonical (L²) coordinates, with derivatives of each order from one to three. -/
theorem weightedAuxCoordinates :
    ∃ D : (Unknown 5 × Unknown 5) →L[ℝ] SmallBranch.AuxPhase, ∀ a,
      let b := Energy.aux (readPotential a.1) (readPotential a.2)
      (∀ p, MemLp (SmallBranch.derivative b p) 2 volume) ∧
      SmallBranch.auxCoordinates b = D a := by
  classical
  choose D hD using auxDerivative_L2
  refine ⟨ContinuousLinearMap.pi D, fun a => ?_⟩
  have h (p) : MemLp (SmallBranch.derivative (weightedReadAux a) p) 2 volume :=
    (memLp_congr_ae (hD p a)).mp (Lp.memLp (D p a))
  refine ⟨h, ?_⟩
  funext p
  change SmallBranch.auxCoordinates (weightedReadAux a) p = _
  simp only [SmallBranch.auxCoordinates, dite_eq_left (h p), ContinuousLinearMap.pi_apply]
  apply Lp.ext
  exact ((h p).coeFn_toLp).trans (hD p a).symm

/-- On a common weighted radius, every auxiliary derivative is in (L²),
and the sum of the canonical derivative norms is as small as prescribed. -/
theorem weightedLift_smallAux (c : Constants) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0 : ℝ), ∀ z, smallData r z → SmallBranch.smallAux ρ (weightedLift c z) := by
  obtain ⟨D, hD⟩ := weightedAuxCoordinates
  let A := solvedAuxiliary c
  let g := fun Z => ∑ p, ‖D (A Z) p‖
  have hA : AnalyticAt ℝ A 0 :=
    (einsteinGerm c 5).analytic.prod (einsteinGauge c 5).correction_analytic
  have hA₀ : A 0 = 0 := by
    unfold A solvedAuxiliary
    rw [(einsteinGerm c 5).origin, (einsteinGauge c 5).correction_zero]
    rfl
  have hg : ContinuousAt g 0 := tendsto_finsetSum _ fun p _ =>
    ((continuous_apply p).continuousAt.comp (D.continuous.continuousAt.comp hA.continuousAt)).norm.tendsto
  have hg₀ : g 0 = 0 := by simp [g, hA₀]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hg.tendsto.eventually_lt_const (show g 0 < ρ from hg₀.symm ▸ hρ))
  refine ⟨r, hr, fun z hz => ?_⟩
  have he : weightedReadAux (A (includeLabel 5 z)) = weightedLift c z := by
    rw [weightedLift, (einstein_bounds c).solution]
    rfl
  have hs := hD (A (includeLabel 5 z))
  change (∀ p, MemLp (SmallBranch.derivative (weightedReadAux (A (includeLabel 5 z))) p) 2 volume) ∧
    SmallBranch.auxCoordinates (weightedReadAux (A (includeLabel 5 z))) = D (A (includeLabel 5 z)) at hs
  refine ⟨he ▸ hs.1, ?_⟩
  have hb : g (includeLabel 5 z) < ρ := h (by rw [dist_zero_right]; exact smallData_include hz)
  rw [SmallBranch.auxNorm, ← he, hs.2]
  exact hb

/-- The weighted lift and energy agree with those from any supplied stationary
class on the intersection with its strong energy ball. -/
theorem weightedLift_agrees_stationaryClass {c : Constants} {R : ℝ} {lift : Amp → Aux}
    (H : SmallBranch.StationaryClass c R lift) :
    ∃ r > (0 : ℝ), r ≤ (einsteinChart c).radius ∧ ∀ z, smallData r z → inBall R (energyData c z) →
      lift (energyData c z) = weightedLift c z ∧
      Energy.action c (energyData c z) 0 (lift (energyData c z)) = (einsteinChart c).energy z := by
  obtain ⟨r, hr, h⟩ := weightedLift_smallAux c H.positive
  obtain ⟨s, hs, hsC, hS⟩ := weightedLift_stationary c
  obtain ⟨t, ht, _, hT⟩ := weightedLift_agreement c
  refine ⟨min r (min s t), lt_min hr (lt_min hs ht),
    ((min_le_right _ _).trans (min_le_left _ _)).trans hsC, fun z hz hy => ?_⟩
  have h0 := smallData_mono (min_le_left _ _) hz
  have h1 := smallData_mono ((min_le_right _ _).trans (min_le_left _ _)) hz
  have h2 := smallData_mono ((min_le_right _ _).trans (min_le_right _ _)) hz
  have he := H.unique _ hy (CarrierLabels.smoothLabels c z) _ (hS z h1) (h z h0)
  exact ⟨he.symm, he ▸ (hT z h2).2.1⟩

end QG.Scalar.Geometry
