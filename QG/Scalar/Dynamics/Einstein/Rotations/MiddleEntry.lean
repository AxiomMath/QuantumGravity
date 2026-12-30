import QG.Canonical.FactorBounds
import QG.Scalar.Fields.Probes.Moments.ResponseMiddleBand
import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

/-! The upper energy cutoff supplies the laboratory input graph for the
signed Taylor estimate of the actual marked word. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseWordUnitary_append
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The incident dilation and the assigned inverse put the upper-banded
input in any fixed ordinary energy graph with a uniform bound. -/
theorem mid_entry_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f)
    (hB : Canonical.FactorBounds f) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v : x.H.E},
      (∀ᵐ r ∂x.F.energy.law v, r ≤ L) →
      x.F.energy.graphBound k (x.J.symm (x.F.scaling L v)) (C * ‖v‖) := by
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [h.1]
    exact Canonical.graphControl_trans (hB f.particle (by simp)).2 (hB f.radial (by simp)).1
  have hInverse : GraphControl x.F.energy x.J.symm := by
    have hComp := Canonical.graphControl_trans hMap h.2.2.2.2
    have hCancel : x.energyMap.trans (x.J.trans x.energyMap).symm = x.J.symm := by
      ext v
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
        LinearIsometryEquiv.symm_apply_apply]
    rwa [hCancel] at hComp
  obtain ⟨q, A, hq, hA, hBound⟩ := hInverse k (Nat.cast_nonneg k)
  refine ⟨A * 2 ^ q, by positivity, fun {L} hL {v} hUpper => ?_⟩
  have hScale : x.F.energy.graphBound q (x.F.scaling L v) (2 ^ q * ‖v‖) := by
    rw [hF] at hUpper ⊢
    exact response_lowBand_scaling c S (zero_lt_one.trans_le hL) hq hUpper
  obtain ⟨z, hz, hzn⟩ := hScale
  obtain ⟨y, hy, hyn⟩ := hBound ⟨_, hz.1⟩
  rw [hz.2] at hyn
  exact ⟨y, hy, (hyn.trans (mul_le_mul_of_nonneg_left hzn hA.le)).trans_eq
    (mul_assoc _ _ _).symm⟩

/-- A Taylor estimate on the laboratory word transfers to the comoving
response with the same exponent and strength interval. -/
theorem mid_quantum_taylor_of_lab (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (h : Assigned x f)
    (hB : Canonical.FactorBounds f) (s : TestsAtMarks)
    (ht : ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm u) y →
      let T := fun b => responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L)) u
      ∃ d : x.H.E, ∀ r : ℝ, |r| * L ≤ 1 →
        ‖T r - T 0 - r • d‖ ≤ C * r^2 * L^(5/2 + 1/20 : ℝ) * ‖y‖) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v : x.H.E},
      (∀ᵐ r ∂x.F.energy.law v, r ≤ L) →
      ∃ d : x.H.E, ∀ r : ℝ, |r| * L ≤ 1 →
        ‖quantumResponse w s L r v - quantumResponse w s L 0 v - r • d‖ ≤
          C * r^2 * L^(5/2 + 1/20 : ℝ) * ‖v‖ := by
  obtain ⟨k, C, hC, hTaylor⟩ := ht
  obtain ⟨A, hA, hGraph⟩ := mid_entry_graph S hF h hB k
  refine ⟨C * A, mul_nonneg hC hA, fun {L} hL {v} hUpper => ?_⟩
  obtain ⟨y, hy, hyn⟩ := hGraph hL hUpper
  obtain ⟨d, hd⟩ := hTaylor hL hy
  let R := (x.F.scaling L).symm
  let T := fun b => responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L))
    (x.F.scaling L v)
  have hWord (r : ℝ) : quantumResponse w s L r v = R (T r) := by
    simpa only [responseExperimentLetters, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      responseWordUnitary_append, responseLetterUnitary, LinearIsometryEquiv.coe_refl, id_eq, R, T]
      using (responseExperimentLetters_apply w (zero_lt_one.trans_le hL) r s v).symm
  refine ⟨R d, fun r hr => ?_⟩
  rw [hWord r, hWord 0, ← map_real_smul R R.continuous, ← map_sub, ← map_sub, R.norm_map]
  calc
    _ ≤ C * r^2 * L^(5/2 + 1/20 : ℝ) * ‖y‖ := hd r hr
    _ ≤ C * r^2 * L^(5/2 + 1/20 : ℝ) * (A * ‖v‖) :=
      mul_le_mul_of_nonneg_left hyn (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
