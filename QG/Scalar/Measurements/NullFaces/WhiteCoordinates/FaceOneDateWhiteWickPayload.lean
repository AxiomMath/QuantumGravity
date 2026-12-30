import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCompactPhase
import QG.Scalar.Fields.Occupation.FockSector
import QG.Canonical.BlackHoles.AffineLaunch

/-! Apply the relative phase estimate to the original fixed-count payload. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition
open scoped Classical Topology
open QG.Canonical.CompactModes (numberGraph)
open QG.Scalar.Evaporation.TerminalPhaseGraph

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open private rapid_mul_polynomial rapid_of_abs_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRealFrame

/-- The assigned factors identify the cylinder vacuum with the realized
physical vacuum through the original field map. -/
theorem whiteWickAssigned_vacuum {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) : x.J (originalSectors x).vac = x.o := by
  let S := originalSectors x
  have hF : S.vac = x.F.o := by
    apply S.ext
    intro n
    exact (S.exponential zero_amplitude n).trans (x.F.exponential 0 zero_amplitude n).symm
  have h := hF.trans (QG.Canonical.BH.assignedCutGround hf).symm
  exact (congrArg x.J h).trans (x.J.apply_symm_apply x.o)

private theorem numberProjection_pure {c : Constants} {x : Realized c} {v : x.H.E} {n : ℕ}
    (hv : ∀ l, l ≠ n → x.F.wave l v =ᵐ[volume] 0) (k : ℕ) :
    x.F.number.P {(k : ℝ)} v = if k = n then v else 0 := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro l
  change x.F.wave l (x.F.number.P {(k : ℝ)} v) =ᵐ[volume] x.F.wave l (if k = n then v else 0)
  have hc := x.F.count {(k : ℝ)} (measurableSet_singleton _) l v
  by_cases hk : k = n
  · subst k
    rw [ite_eq_left rfl]
    by_cases hl : l = n
    · subst l
      filter_upwards [hc] with a ha
      simpa only [Set.mem_singleton_iff, eq_self, ite_true] using ha
    · filter_upwards [hc, hv l hl] with a ha hz
      simp only [ha, hz, Pi.zero_apply, ite_self]
  · rw [ite_eq_right hk]
    by_cases hl : l = k
    · subst l
      filter_upwards [hc, hv k hk, QG.Scalar.Fields.wave_zero S k] with a ha hz h0
      change x.F.wave k 0 a = (0 : Sector k) a at h0
      simp only [ha, hz, h0, Pi.zero_apply, ite_self]
    · have hl' : (l : ℝ) ≠ (k : ℝ) := by exact_mod_cast hl
      filter_upwards [hc, QG.Scalar.Fields.wave_zero S l] with a ha h0
      change x.F.wave l 0 a = (0 : Sector l) a at h0
      rw [ha, h0, Set.mem_singleton_iff, ite_eq_right hl']
      rfl

/-- The fixed-count wave condition gives the original third number moment
with its exact weight, including the original coherent vacuum at count zero. -/
theorem whiteWickNumberGraph_of_count {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E)
    (hv : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) :
    numberGraph x v (Real.sqrt ((1 + (n : ℝ))^3) * ‖v‖) := by
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hEq (k : ℕ) : (1 + (k : ℝ))^3 * ‖x.F.number.P {(k : ℝ)} v‖^2 =
      if k = n then (1 + (n : ℝ))^3 * ‖v‖^2 else 0 := by
    rw [numberProjection_pure hv k]
    by_cases hk : k = n <;> simp [hk]
  simp_rw [hEq]
  exact hasSum_ite_eq _ _

/-- A fixed-count ideal target supplies the original number graph. The incoming
payload can be any vector, and its error enters through the switch isometry. -/
theorem whiteWickCompactSwitch_compare_count {c : Constants} (x : Realized c) (b : WhiteBasis)
    (T U : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (hU : CubicSymmetric (tensorCoeff U b)) (t : ℝ) (V₀ : Unitary x.H x.H)
    (hVac : x.J (originalSectors x).vac = x.o) :
    let S := originalSectors x
    ∃ V W : Unitary x.H x.H,
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop (𝓝 (V v))) ∧
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b U n) t v) atTop (𝓝 (W v))) ∧
      let G := (V₀.trans (V.trans W.symm)).trans x.J
      ‖G.symm x.o - S.vac‖ ≤ |t| * (Real.sqrt 6 * ‖T - U‖) + ‖V₀.symm S.vac - S.vac‖ ∧
      ∀ (v y : x.H.E) (n : ℕ), (∀ m, m ≠ n → x.F.wave m y =ᵐ[volume] 0) →
        ‖G v - x.J y‖ ≤ ‖V₀ y - y‖ +
          (|t| * (18 * ‖T - U‖)) * (Real.sqrt ((1 + (n : ℝ))^3) * ‖y‖) + ‖v - y‖ := by
  intro S
  have hSwitch := whiteWickCompactSwitch_compare x b T U hT hU t V₀ hVac
  obtain ⟨V, W, hV, hW, hVacuum, hGraph⟩ := hSwitch
  let G := (V₀.trans (V.trans W.symm)).trans x.J
  refine ⟨V, W, hV, hW, hVacuum, fun v y n hy => ?_⟩
  have h := hGraph y y _ (whiteWickNumberGraph_of_count x n y hy)
  rw [sub_self, norm_zero, add_zero] at h
  calc
    ‖G v - x.J y‖ ≤ ‖G v - G y‖ + ‖G y - x.J y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [← map_sub, G.norm_map, add_comm ‖v - y‖]
      exact add_le_add h le_rfl

/-- A rapid Hilbert tensor defect pays the relative-phase error uniformly
on any payload family with a polynomial original number-graph budget. -/
theorem whiteWickHilbertComparison_rapid {e δ M : ℝ → ℝ} {A p : ℝ}
    (hA : 0 < A) (hp : 0 ≤ p) (hδ : rapid atTop id δ)
    (hM : ∀ᶠ K : ℝ in atTop, |M K| ≤ A * K ^ p)
    (he : ∀ᶠ K : ℝ in atTop, |e K| ≤ |δ K * M K|) : rapid atTop id e := by
  apply rapid_of_abs_le (rapid_mul_polynomial hA hp hM hδ)
  simpa only [mul_comm] using he

/-- Rapid metaplectic and incoming errors combine with a rapid cubic defect
and a polynomial graph price on the original payload. Take the incoming error
to be zero for the vacuum comparison. -/
theorem whiteWickSwitchComparison_rapid {e δ M a b : ℝ → ℝ} {A p : ℝ}
    (hA : 0 < A) (hp : 0 ≤ p) (hδ : rapid atTop id δ)
    (hM : ∀ᶠ K : ℝ in atTop, |M K| ≤ A * K ^ p)
    (ha : rapid atTop id a) (hb : rapid atTop id b)
    (he : ∀ᶠ K : ℝ in atTop, |e K| ≤ |a K| + |δ K * M K| + |b K|) : rapid atTop id e := by
  intro q hq
  obtain ⟨B, hB, hD⟩ := (whiteWickHilbertComparison_rapid hA hp hδ hM
    (e := fun K => δ K * M K) (Filter.Eventually.of_forall fun _ => le_rfl)) q hq
  obtain ⟨C, hC, h₁⟩ := ha q hq
  obtain ⟨D, hD₀, h₂⟩ := hb q hq
  refine ⟨C + B + D, by positivity, ?_⟩
  filter_upwards [he, h₁, hD, h₂] with K he h₁ hD h₂
  exact he.trans ((add_le_add (add_le_add h₁ hD) h₂).trans_eq (by ring))

end QG.Scalar.Laboratory
