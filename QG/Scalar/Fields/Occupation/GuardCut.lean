import QG.Scalar.Fields.Occupation.GuardSwitch
import QG.Scalar.Fields.Occupation.SelectorWeight

/-! The installed sharp region, independent smooth input and first number projection. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert} {c : Constants} {s : Schedule} {S : Sectors H} {M : Spectrum H}

theorem selectorCommutes.gate (hM : selectorCommutes c s S M) {D : Op H}
    (h : jointMultiplier c s S D) : Commute D (tripleGate M) := by
  rw [tripleGate, ← boundedInd M measurableSet_Ici]
  exact hM _ h (indBB measurableSet_Ici)

theorem selectorCommutes.region (hM : selectorCommutes c s S M) (base J : ℝ) :
    let P := sharpProjection c s base J S * tripleGate M
    IsSelfAdjoint P ∧ P * P = P :=
  commuting_projection (sharpProjection_spec c s base J S) (tripleGate_spec M)
    (hM.gate (sharp_joint c s base J S))

theorem selectorCommutes.support (hM : selectorCommutes c s S M) (b : Guard.Steps)
    {base J : ℝ} (hb : 1 < base) (hJ : 0 < J) :
    let P := sharpProjection c s base J S * tripleGate M
    let T := smoothMask c s base J b S * tripleSwitch b M
    P * T = T ∧ 0 ≤ T ∧ T ≤ P := by
  let P := sharpProjection c s base J S * tripleGate M
  let T := smoothMask c s base J b S * tripleSwitch b M
  have he : P * T = T := by
    dsimp only [P,T]
    rw [mul_assoc, ← mul_assoc (tripleGate M), ← (hM.gate (smooth_joint c s base J b S)).eq,
      mul_assoc _ (tripleGate M), tripleGate_mul_switch, ← mul_assoc,
      sharpProjection_mul_smoothMask c s base J b S hb hJ]
  obtain ⟨hp, hn⟩ := spectral_switch ((guardObservable c s).spectral S)
    (smoothSymbol_borel base J b) (smoothSymbol_bounds base J b)
  obtain ⟨hp', hn'⟩ := spectral_switch M (triple_borel b) (step_bounds b.support.2.2.2.2.1)
  have ht : 0 ≤ T := Commute.mul_nonneg hp hp' (hM _ (smooth_joint c s base J b S) (triple_borel b))
  have hnT : ‖T‖ ≤ 1 := (norm_mul_le _ _).trans (by
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by rw [one_mul]; exact hn'))
  exact ⟨he, ht, supported_le_projection (hM.region base J) he ht hnT⟩

variable {x : Realized c} {J base : ℝ}

/-- The actual operator test and both number cutoffs on the same realization.
The caller may still increase the sharp base to meet later energy estimates. -/
theorem guard_cut_with_projections (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hs : 0 < s.floor) (hb : 2 * r s.floor ≤ base) (hJ : 0 < J) :
    ∃ (g : Guard.Cut x s J) (P : Op x.H), Guard.first g P ∧
      g.base = base ∧ g.steps = guardSteps ∧ g.w = selectorWeight ∧
      g.a = (roundedObservable c).spectral S ∧ selectorCommutes c s S g.M ∧
      0 ≤ g.guardOp ∧ g.guardOp ≤ g.Pg ∧
      g.Pg = sharpProjection c s base J S * tripleGate g.M ∧
      g.guardOp = smoothMask c s base J guardSteps S * tripleSwitch guardSteps g.M ∧
      P = numberCountProjection c S * g.Pg := by
  have hb' : 1 < base := by
    have hr : 1 ≤ r s.floor := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    linarith
  obtain ⟨M,hm,hM⟩ := selector_exists selectorWeight selectorWeight_spec s S hF
  let Pg := sharpProjection c s base J S * tripleGate M
  let T := smoothMask c s base J guardSteps S * tripleSwitch guardSteps M
  obtain ⟨hp,hpp⟩ := hM.region base J
  obtain ⟨he,hpos,hle⟩ := hM.support guardSteps hb' hJ
  let g : Guard.Cut x s J := {
    base := base
    high := ⟨hs,hb,hJ⟩
    steps := guardSteps
    w := selectorWeight
    slow := selectorWeight_spec
    a := (roundedObservable c).spectral S
    roundedSum := rounded_diagonal S hF
    M := M
    separated := hm
    Pg := Pg
    region := ⟨hp,hpp,fun v n => by
      rw [hF]
      exact sharpProjection_wave c s base J S (tripleGate M v) n⟩
    guardOp := T
    switches := ⟨IsSelfAdjoint.of_nonneg hpos, he, fun v n => by
      rw [hF]
      exact smoothMask_wave c s base J guardSteps S (tripleSwitch guardSteps M v) n⟩
    rows := numberMultiplier c guardSteps S
    split := ⟨fun i v n => by
      rw [hF]
      exact numberMultiplier_wave c guardSteps S i n v, fun v _ =>
      numberMultiplier_square_sum c guardSteps S v⟩ }
  have comm {D : Op x.H} (h : jointMultiplier c s S D) : Commute D Pg :=
    (h.commute (sharp_joint c s base J S)).mul_right (hM.gate h)
  obtain ⟨hq,hqq⟩ := commuting_projection (numberCountProjection_spec c S)
    ⟨hp,hpp⟩ (comm (count_joint c s S))
  refine ⟨g, numberCountProjection c S * Pg, ⟨hq,hqq,?_,?_,?_⟩, rfl, rfl, rfl, rfl, hM, hpos, hle, rfl, rfl, rfl⟩
  · change numberCountProjection c S * Pg * Pg = _
    rw [mul_assoc, show Pg * Pg = Pg from hpp]
  · change numberCountProjection c S * Pg * numberMultiplier c guardSteps S 0 * Pg =
      numberMultiplier c guardSteps S 0 * Pg
    rw [mul_assoc (numberCountProjection c S), ← (comm (first_joint c s guardSteps S)).eq,
      ← mul_assoc (numberCountProjection c S) (numberMultiplier c guardSteps S 0),
      (numberCountProjection_first c guardSteps S).1, mul_assoc,
      show Pg * Pg = Pg from hpp]
  · intro v n
    rw [hF]
    exact numberCountProjection_wave c S n (Pg v)

theorem guard_cut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hs : 0 < s.floor) (hb : 2 * r s.floor ≤ base) (hJ : 0 < J) :
    ∃ (g : Guard.Cut x s J) (P : Op x.H), Guard.first g P ∧
      g.base = base ∧ g.steps = guardSteps ∧ g.w = selectorWeight ∧
      g.a = (roundedObservable c).spectral S ∧ selectorCommutes c s S g.M ∧
      0 ≤ g.guardOp ∧ g.guardOp ≤ g.Pg := by
  obtain ⟨g,P,hP,hbase,hsteps,hw,ha,hM,hpos,hle,_,_,_⟩ := guard_cut_with_projections S hF hs hb hJ
  exact ⟨g,P,hP,hbase,hsteps,hw,ha,hM,hpos,hle⟩

end QG.Scalar.Fields
