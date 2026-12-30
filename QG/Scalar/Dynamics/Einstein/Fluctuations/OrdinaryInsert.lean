import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn

/-! Ordinary field insertion on columns at the moving incident scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- Inserting the ordinary field at strength `L` costs one order of the
shifted energy graph and the corresponding factor of the incident radius. -/
theorem ScaleColumn.ordinary_insert {c : Constants} {x : Realized c} {s : ResponseScale}
    {p : ℕ → ℝ} {u : ℕ → x.H.E} (hu : ScaleColumn x.F.energy s p u) (w : Field x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : ℕ → Amp}
    (hf : ∀ᶠ n in atTop, Amplitude (f n) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (f n)))
    (hSize : ∀ j ε, 0 < (ε : ℝ) → ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight j) (f n)) ≤ (s.L n)^ε) :
    ∃ v, ScaleColumn x.F.energy s ((s.L*s.R)*p) v ∧
      ∀ᶠ n in atTop, Graph (w.freeΦ (s.L n • f n)).operator (u n) (v n) := by
  classical
  let a (n : ℕ) := s.L n • f n
  let G (n : ℕ) := ∃ y, Graph (w.freeΦ (a n)).operator (u n) y
  let v (n : ℕ) := if h : G n then h.choose else 0
  have hE : x.F.energy.nonnegative := by
    rw [hF]
    exact (S.energyScale c.quantum).nonnegative
  have hLocal (m : ℕ) : ∃ D > (0 : ℝ), ∀ n, 0 ≤ s.L n → Amplitude (f n) →
      Amplitude (weightAmp (labelWeight m) (f n)) → ∀ j : ℕ, j ≤ m → ∀ {z : x.H.E},
      Graph (x.F.energy.power (j+1 : ℕ)) (u n) z →
      ∃ y, Graph (w.freeΦ (a n)).operator (u n) y ∧ x.F.energy.graphBound j y
        (D * s.L n * normAmp (weightAmp (labelWeight m) (f n)) * ‖z‖) := by
    obtain ⟨D, hD, hLift⟩ := response_ordinary_half_energy_lift (c := c) S m
    refine ⟨D, hD, ?_⟩
    intro n hLn hfn hfw j hj z hz
    have ha : Amplitude (a n) := line_valid hfn (s.L n)
    have haw : Amplitude (weightAmp (labelWeight m) (a n)) := by
      dsimp only [a]
      rw [weightAmp_real_smul]
      exact line_valid hfw (s.L n)
    have hStone : Stone (w.freeΦ (a n)) (fun t => S.displacement (t • a n)) := by
      have h := w.ordinary (a n) ha
      rw [hF] at h
      exact h
    obtain ⟨z', hz', hz'N⟩ := powerMono hE
      (show (j : ℝ) + 1/2 ≤ ((j+1 : ℕ) : ℝ) by norm_num) hz
    rw [hF] at hz'
    obtain ⟨y, hy, hPrice⟩ :=
      hLift j (Nat.cast_nonneg j) (Nat.cast_le.mpr hj) ha haw hStone hz'
    rw [← hF] at hPrice
    refine ⟨y, hy, bound_enlarge hPrice ?_⟩
    dsimp only [a]
    rw [weightAmp_real_smul, normAmp_real_smul _ hfw, abs_of_nonneg hLn, ← mul_assoc D]
    exact mul_le_mul_of_nonneg_left hz'N
      (mul_nonneg (mul_nonneg hD.le hLn) (Real.sqrt_nonneg _))
  obtain ⟨_, _, hAtZero⟩ := hLocal 0
  obtain ⟨_, _, hFirst⟩ := hu.2 1 1 zero_lt_one
  have hGraph : ∀ᶠ n in atTop, Graph (w.freeΦ (a n)).operator (u n) (v n) := by
    filter_upwards [s.large.eventually_ge_atTop 0, hf, hFirst] with n hLn hfn hInput
    obtain ⟨z, hz, _⟩ := hInput 1 le_rfl
    obtain ⟨y, hy, _⟩ := hAtZero n hLn hfn.1 (hfn.2 0) 0 le_rfl hz
    have hn : G n := ⟨y, hy⟩
    simpa only [v, dite_eq_left hn] using hn.choose_spec
  refine ⟨v, ⟨?_, ?_⟩, hGraph⟩
  · filter_upwards [s.range, hu.1] with n hr hp
    have hR₀ := zero_le_one.trans hr.1
    exact mul_nonneg (mul_nonneg (hR₀.trans hr.2) hR₀) hp
  · intro m ε hε
    let δ := ε/2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨C, hC, hInput⟩ := hu.2 (m+1) δ hδ
    obtain ⟨D, hD, hInsert⟩ := hLocal m
    refine ⟨D*C, mul_nonneg hD.le hC, ?_⟩
    filter_upwards [s.range, hf, hInput, hGraph, hSize m δ hδ]
      with n hr hfn hInput hv hSmall j hj
    have hLn : 0 < s.L n := (zero_lt_one.trans_le hr.1).trans_le hr.2
    obtain ⟨z, hz, hzN⟩ := hInput (j+1) (Nat.succ_le_succ hj)
    obtain ⟨y, hy, hPrice⟩ := hInsert n hLn.le hfn.1 (hfn.2 m) j hj hz
    rw [graphUnique hv hy]
    apply bound_enlarge hPrice
    calc
      _ ≤ (D * s.L n * (s.L n)^δ) * ((s.R n)^(j+1) * (C * (s.L n)^δ * p n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSmall (mul_nonneg hD.le hLn.le)) hzN
          (norm_nonneg _) (by positivity)
      _ = _ := by
        have hLoss : (s.L n)^δ * (s.L n)^δ = (s.L n)^ε := by
          rw [← Real.rpow_add hLn, show δ + δ = ε from add_halves ε]
        change _ = (s.R n)^j * (D*C * (s.L n)^ε * ((s.L n*s.R n)*p n))
        rw [← hLoss, pow_succ]
        ring

end QG.Scalar.Fields
