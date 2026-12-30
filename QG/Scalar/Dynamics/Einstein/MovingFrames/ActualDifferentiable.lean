import QG.Scalar.Dynamics.Einstein.Fluctuations.LetterTaylor
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Canonical.FactorBounds

/-! The first strong derivative of the literal marked response at interior strengths. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseWordUnitary_append
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private mid_letter_cases from QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
open private fieldLine_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem response_actual_entry_smooth (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) {L R : ℝ} (hL : 0 < L)
    {v : x.H.E} (hv : ∀ᵐ r ∂x.F.energy.law v, r ≤ R) (m : ℕ) :
    ∃ y, Graph (x.F.energy.power m) (x.J.symm (x.F.scaling L v)) y := by
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [h.1]
    exact QG.Canonical.graphControl_trans
      (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  have hInverse : GraphControl x.F.energy x.J.symm := by
    have hComp := QG.Canonical.graphControl_trans hMap h.2.2.2.2
    have hCancel : x.energyMap.trans (x.J.trans x.energyMap).symm = x.J.symm := by
      ext u
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
        LinearIsometryEquiv.symm_apply_apply]
    rwa [hCancel] at hComp
  obtain ⟨q, _, hq, _, hBound⟩ := hInverse m (Nat.cast_nonneg m)
  have hPos := (freeOrbit x.F c.quantum).positive
  obtain ⟨y, hy, _⟩ := graphOfDomination (powerMeas q) bbOne.1
    (graphOne x.F.energy v) (Real.rpow_nonneg (by positivity : 0 ≤ 1 + max 0 R) q)
    (by
      filter_upwards [hv, positiveAE hPos v] with r hr hr₀
      simp only [powerSymbol, Complex.norm_real, Pi.one_apply, norm_one, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + r) _)]
      exact Real.rpow_le_rpow (by positivity)
        (add_le_add_right (hr.trans (le_max_right (0 : ℝ) R)) 1) hq)
  have hScale : x.F.energy.graphBound q (x.F.scaling L v) ((max 1 L⁻¹)^q * ‖y‖) := by
    rw [hF] at hy ⊢
    exact sharpReturn_scaling_power c S hL hq hy
  obtain ⟨z, hz, _⟩ := hScale
  obtain ⟨u, hu, _⟩ := hBound ⟨_, hz.1⟩
  exact ⟨u, hu⟩

/-- On bounded incident-energy support the physical response has a strong
first derivative at every strength in the open small-kick interval. -/
theorem response_actual_differentiable (w : Field x) (s : TestsAtMarks) (_hs : FixedList s)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    {L R b : ℝ} (hL : 1 ≤ L) (hb : |b| * L < 1)
    {v : x.H.E} (hv : ∀ᵐ r ∂x.F.energy.law v, r ≤ R) :
    DifferentiableAt ℝ (fun r => quantumResponse w s L r v) b := by
  have hLp := zero_lt_one.trans_le hL
  let letters := s.flatMap (responseActualMarkLetters w L)
  let u := x.F.scaling L v
  let Smooth (z : x.H.E) := ∀ m : ℕ, ∃ y, Graph (x.F.energy.power m) (x.J.symm z) y
  have hEntry : Smooth u := response_actual_entry_smooth S hF h hFactors hLp hv
  have hLetter (i : ResponseLetter x) (hi : i ∈ letters) {z : x.H.E} (hz : Smooth z) :
      Smooth (responseLetterUnitary w b i z) := by
    intro m
    obtain ⟨k, _, _, _, hTaylor⟩ := mid_letter_taylor w a S B hx hF h s m zero_lt_one
    obtain ⟨y, hy⟩ := hz k
    obtain ⟨_, _, _, hValue⟩ := hTaylor hL i hi hy
    obtain ⟨p, hp, _⟩ := (hValue b hb.le).1
    exact ⟨p, hp⟩
  have hDifferentiate : ∀ (word : List (ResponseLetter x)),
      (∀ i ∈ word, i ∈ letters) →
      Smooth (responseWordUnitary w b word u) ∧
      DifferentiableAt ℝ (fun r => responseWordUnitary w r word u) b := by
    intro word
    induction word with
    | nil =>
      intro _
      exact ⟨hEntry, differentiableAt_const _⟩
    | cons i rest ih =>
      intro hSub
      have hi := hSub i List.mem_cons_self
      obtain ⟨hTail, hDeriv⟩ := ih (fun j hj => hSub j (List.mem_cons_of_mem _ hj))
      refine ⟨hLetter i hi hTail, ?_⟩
      let z := responseWordUnitary w b rest u
      have hLine :
          (∀ y, ContinuousAt (fun r => responseLetterUnitary w r i y) b) ∧
          DifferentiableAt ℝ (fun r => responseLetterUnitary w r i z) b := by
        cases i with
        | inl U =>
          refine ⟨fun _ => continuousAt_const, ?_⟩
          change DifferentiableAt ℝ (fun _ : ℝ => U z) b
          exact differentiableAt_const _
        | inr g =>
          rcases mid_letter_cases w L s (.inr g) hi with ⟨_, he⟩ | ⟨_, _, he⟩ |
            ⟨label, _, t, ht, he⟩
          · cases he
          · cases he
          have htL : |t| = L := ht.trans (abs_of_pos hLp)
          cases he
          have hValid := line_valid
            (dilate_valid hLp (amplitude_valid c.quantum label)) t
          obtain ⟨y, hy⟩ := hTail 1
          obtain ⟨_, _, hGenerate⟩ := mid_kick_generator w a S B hx hF label 0
          obtain ⟨d, hd, _⟩ := hGenerate hL t htL hy
          exact ⟨fun y => (fieldLine_continuous w hValid y).continuousAt,
            (stoneAlong (w.physical _ hValid) hd b).2.differentiableAt⟩
      exact (response_moving_clock_deriv (fun r => responseLetterUnitary w r i)
        hLine.1 hDeriv.hasDerivAt hLine.2.hasDerivAt).differentiableAt
  have hLab := (hDifferentiate letters (fun _ hi => hi)).2
  let D := (x.F.scaling L).symm
  have hWord (r : ℝ) : quantumResponse w s L r v = D (responseWordUnitary w r letters u) := by
    simpa only [responseExperimentLetters, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      responseWordUnitary_append, responseLetterUnitary, LinearIsometryEquiv.coe_refl, id_eq,
      D, letters, u] using (responseExperimentLetters_apply w hLp r s v).symm
  simp_rw [hWord]
  exact ((D.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    b hLab.hasDerivAt).differentiableAt

end QG.Scalar.Fields
