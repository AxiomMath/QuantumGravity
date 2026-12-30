import QG.Scalar.Dynamics.Radiation.Profiles.BroadLeadingTransport
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open private broad_leading_rate from QG.Scalar.Dynamics.Radiation.Profiles.BroadLeadingTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- A two-date solution on the joint core with simultaneous transport
for every sequence of starting and finishing dates in the segment. -/
structure BroadJointFlow {H : Hilbert} (J : Spectrum H) (L : ℕ → ℝ) (t a : ℝ)
    (A : ℕ → ℝ → Module.End ℂ (movingEnergyCore J))
    (U : ℕ → ℝ → ℝ → Unitary H H) : Prop where
  orbit : ∀ᶠ n in atTop, (∀ r v, U n r r v = v) ∧
        (∀ r s t v, U n s t (U n r s v) = U n r t v) ∧
        ∀ (r s : ℝ), s ∈ uIcc 0 t → ∀ v : movingEnergyCore J,
          ∃ w : movingEnergyCore J, U n r s v.1 = w.1 ∧
            HasDerivAt (fun q => U n r q v.1) ((Complex.I * (a : ℂ)) • (A n s w).1) s
  columns : ∀ r s : ℕ → ℝ, (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
        ∀ v, Einstein.JointColumn J L v →
          Einstein.JointColumn J L (fun n => U n (r n) (s n) (v n))

/-- One two-date propagator preserves every joint column when its imaginary
form prices are eventually arbitrarily small multiples of the log scale. -/
theorem broad_joint_evolution {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {t : ℝ} (a : ℝ)
    (A : ℕ → ℝ → Module.End ℂ (movingEnergyCore J))
    (hA : ∀ᶠ n in atTop, BroadHamiltonian J (uIcc 0 t) (A n))
    (hForm : ∀ p : ℕ, 1 ≤ p → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      BroadImaginary J J p (A n s) (ε * Real.log (L n))) :
    ∃ U : ℕ → ℝ → ℝ → Unitary H H, BroadJointFlow J L t a A U := by
  choose! T hT hEq using
    fun n (hn : BroadHamiltonian J (uIcc 0 t) (A n)) => hn.velocity hJ a
  choose! U hId hCompose hProp hDeriv using
    fun n (hn : BroadHamiltonian J (uIcc 0 t) (A n)) => broad_evolution hJ (hT n hn)
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hA] with n hn
    refine ⟨hId n hn, hCompose n hn, ?_⟩
    intro r s hs v
    obtain ⟨w, hw, hd⟩ := hDeriv n hn r s v
    rw [hEq n hn s hs, LinearMap.smul_apply, Submodule.coe_smul_of_tower] at hd
    exact ⟨w, hw, hd⟩
  · intro r s hr hs v hv m ξ hξ
    cases m with
    | zero =>
      obtain ⟨C, hC, hV⟩ := hv 0 ξ hξ
      refine ⟨C, hC, ?_⟩
      filter_upwards [hV] with n hn
      obtain ⟨z, hz, hzNorm⟩ := hn
      have hvEq : v n = z := (powerZero J _ _).mp (by simpa only [Nat.cast_zero] using hz)
      refine ⟨U n (r n) (s n) (v n), ?_, ?_⟩
      · rw [Nat.cast_zero, powerZero]
      · rwa [(U n (r n) (s n)).norm_map, hvEq]
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      obtain ⟨C, hC, hV⟩ := hv (m + 1) (ξ / 2) (half_pos hξ)
      obtain ⟨ε, hε, hRate⟩ := broad_leading_rate a 0 le_rfl (t := t) (half_pos hξ)
      refine ⟨C, hC, ?_⟩
      filter_upwards [hA, hV, hForm (m + 1) hm ε hε, hL.eventually hRate,
        hL.eventually (eventually_ge_atTop 1)] with n hn hInput hSmall hRateAt hLn
      have hInterval : uIcc (r n) (s n) ⊆ uIcc 0 t := uIcc_subset_uIcc (hr n) (hs n)
      have hWidth : |s n - r n| ≤ |t| := by
        simpa only [sub_zero] using abs_sub_le_of_uIcc_subset_uIcc hInterval
      have hSkewForm : ∀ q ∈ uIcc (r n) (s n),
          BroadForm J J (m + 1) (T n q) (|a| * (ε * Real.log (L n))) := by
        intro q hq
        rw [hEq n hn q (hInterval hq)]
        exact (hSmall q (hInterval hq)).form a
      obtain ⟨z, hz, hzNorm⟩ := hInput
      obtain ⟨u, hu, huNorm⟩ := hProp n hn J hJ (broad_marginal_self J) (m + 1)
        (r n) (s n) _ hSkewForm (v n) z hz
      have hCost : 0 ≤ |a| * (ε * Real.log (L n)) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg hε.le (Real.log_nonneg hLn))
      have hFactor : Real.exp (|a| * (ε * Real.log (L n)) * |s n - r n|) + 2 ≤
          (L n) ^ (ξ / 2) := by
        have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hWidth hCost)
        refine (add_le_add hExp (le_refl (2 : ℝ))).trans ?_
        simpa only [zero_add] using hRateAt t right_mem_uIcc
      refine ⟨u, hu, huNorm.trans ?_⟩
      calc
        _ ≤ (L n) ^ (ξ / 2) * (C * (L n) ^ (ξ / 2)) :=
          mul_le_mul hFactor hzNorm (norm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hLn) _)
        _ = C * (L n) ^ ξ := by
          rw [mul_left_comm _ C, ← Real.rpow_add (zero_lt_one.trans_le hLn), add_halves]

end QG.Scalar.Dynamics.Radiation
