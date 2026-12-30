import QG.Scalar.Fields.Newton.Readings.HighQuadratic
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUniform

/-! Uniform quadratic estimates for the calibration bank. -/

noncomputable section

open Filter
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Radiation
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Eventual bounds on all cofinal selections are eventually uniform over the bank. -/
theorem orbit_calibration_uniform (B : ℕ → Finset ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ d : ℕ → ℕ,
      (∀ᶠ n in atTop, d n ∈ B (φ n)) → ∀ᶠ n in atTop, P (φ n) (d n)) :
    ∀ᶠ n in atTop, ∀ d ∈ B n, P n d :=
  broad_uniform (fun n d => d ∈ B n) P (fun φ hφ d hd => h φ hφ d (.of_forall hd))

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The finite-bank sum has quadratic estimates when every cofinal selection does
and the bank cardinality is subpower in the logarithmic scale. -/
theorem orbit_calibration_quadratic_sum {I : Set ℝ} {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (B : ℕ → Finset ℕ)
    (hCard : subpower atTop (Real.log ∘ L) (fun n => ((B n).card : ℝ)) 0)
    (A : ℕ → ℕ → ℝ → EndJ)
    (hA : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ d : ℕ → ℕ,
      (∀ᶠ n in atTop, d n ∈ B (φ n)) →
        HighQuadratic c I (L ∘ φ) (fun n => A (φ n) (d n))) :
    HighQuadratic c I L (fun n s => ∑ d ∈ B n, A n d s) := by
  classical
  constructor
  · have hHam := orbit_calibration_uniform B (fun n d => BroadHamiltonian Jc I (A n d))
      (fun φ hφ d hd => (hA φ hφ d hd).1)
    filter_upwards [hHam] with n hn
    have hSum (D : Finset ℕ) : (∀ d ∈ D, BroadHamiltonian Jc I (A n d)) →
        BroadHamiltonian Jc I (fun s => ∑ d ∈ D, A n d s) := by
      induction D using Finset.induction_on with
      | empty =>
        intro _
        have hZero : BroadHamiltonian Jc I (fun _ => 0) := by
          refine ⟨fun _ _ _ _ => by simp, fun _ => continuousOn_const, ?_, ?_⟩
          · exact fun _ => ⟨0, le_rfl, fun _ _ _ => by simp⟩
          · refine fun _ _ => ⟨0, le_rfl, ?_⟩
            intro s hs k v hv y z hy hz
            simp
        simpa only [Finset.sum_empty] using hZero
      | insert d D hd ih =>
        intro hD
        have hHead := hD d (Finset.mem_insert_self d D)
        have hTail := ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
        simpa only [Finset.sum_insert hd] using hHead.add hTail
    exact hSum (B n) hn
  · intro p hp
    let Good (n d : ℕ) (M : ℝ) : Prop :=
      ∀ s ∈ I, ∀ G : Spectrum completedHilbert, G = Jc ∨ G = Ec →
        BroadImaginary Jc G p (A n d s) M
    have hUniform (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in atTop, ∀ d ∈ B n, Good n d (Real.log (L n)^ε) := by
      apply orbit_calibration_uniform B
      intro φ hφ d hd
      obtain ⟨C, hC, hForm⟩ := (hA φ hφ d hd).2 p hp
      filter_upwards [hC ε hε, hForm] with n hCost hn
      rw [zero_add] at hCost
      intro s hs G hG
      exact (hn s hs G hG).mono ((le_abs_self _).trans hCost)
    let S (n k : ℕ) : Prop := ∀ d ∈ B n, Good n d (k : ℝ)
    have hRounded (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in atTop, S n ⌈Real.log (L n)^ε⌉₊ := by
      filter_upwards [hUniform ε hε] with n hn
      intro d hd s hs G hG
      exact (hn d hd s hs G hG).mono (Nat.le_ceil _)
    let q (n : ℕ) : ℕ := if h : ∃ k, S n k then Nat.find h else 0
    have hLog := Real.tendsto_log_atTop.comp hL
    have hSubpower : subpower atTop (Real.log ∘ L) (fun n => (q n : ℝ)) 0 := by
      intro ε hε
      have hHalf := half_pos hε
      filter_upwards [hRounded (ε/2) hHalf, hLog.eventually_gt_atTop 0,
        ((tendsto_rpow_atTop hHalf).comp hLog).eventually_ge_atTop (2 : ℝ)]
        with n hn hPos hLarge
      have hExists : ∃ k, S n k := ⟨_, hn⟩
      have hMin : q n ≤ ⌈Real.log (L n)^(ε/2)⌉₊ := by
        change (if h : ∃ k, S n k then Nat.find h else 0) ≤ _
        rw [dite_eq_left hExists]
        exact Nat.find_min' hExists hn
      let x := Real.log (L n)^(ε/2)
      change (2 : ℝ) ≤ x at hLarge
      change 0 < Real.log (L n) at hPos
      have hx : 0 ≤ x := Real.rpow_nonneg hPos.le _
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), zero_add]
      calc
        (q n : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast hMin
        _ ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
        _ ≤ 2 * x := by linarith only [hLarge]
        _ ≤ x * x := mul_le_mul_of_nonneg_right hLarge hx
        _ = _ := by dsimp only [x, Function.comp_apply]; rw [← Real.rpow_add hPos, add_halves]
    refine ⟨fun n => ((B n).card : ℝ) * (q n : ℝ),
      closing_pair_subpower_mul hLog hCard hSubpower, ?_⟩
    filter_upwards [hRounded 1 zero_lt_one] with n hn
    have hExists : ∃ k, S n k := ⟨_, hn⟩
    have hPrice : S n (q n) := by
      change S n (if h : ∃ k, S n k then Nat.find h else 0)
      rw [dite_eq_left hExists]
      exact Nat.find_spec hExists
    intro s hs G hG
    have hSum := BroadImaginary.sum (B n) (M := fun _ => (q n : ℝ))
      (fun d hd => hPrice d hd s hs G hG)
    simpa only [Finset.sum_const, nsmul_eq_mul] using hSum

end QG.Scalar.Dynamics.Einstein
