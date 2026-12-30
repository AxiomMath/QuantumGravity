import QG.Scalar.Fields.Transfers.MovingNormalCore
import QG.Scalar.Fields.Newton.Readings.NewtonReadComponents

/-! Ordered words of the centred one-body coordinates in a joint laboratory multiplier,
`sp:II:dy:high-expansion`. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {d : ℕ}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

/-- Keep the coordinate order in the derivative, including on the
comoving side where each factor is a sum of two unbounded columns. -/
def newtonReadWord (T : Fin d → EndE) {i : ℕ} (a : Fin i → Fin d) : EndE :=
  (List.ofFn fun j => T (a j)).prod

/-- The full term of order i, before separating the powers of L⁻¹. -/
def newtonReadLayer (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (T : Fin d → EndE)
    (i : ℕ) : EndE :=
  ∑ a : Fin i → Fin d, (newtonReadCoefficient g x i a : ℂ) • newtonReadWord T a

/-- Taylor polynomial in the actual displaced generators. -/
def newtonReadPolynomial (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (T : Fin d → EndE)
    (n : ℕ) : EndE :=
  ∑ i ∈ Finset.range (n+1), newtonReadLayer g x T i

/-- Each ordered factor advances the graph order by the fixed step `s`. -/
theorem newton_read_word_bound_step {T : Fin d → EndE} {P : ℝ} (hP : 0 ≤ P)
    {m i s : ℕ} (hs : 0 < s)
    (hT : ∀ j k, m ≤ k → k < m+i*s → movingCoreBound (T j) k (k+s) P)
    (a : Fin i → Fin d) :
    movingCoreBound (newtonReadWord T a) m (m+i*s) (P^i) := by
  induction i generalizing m with
  | zero =>
    intro v
    simp [newtonReadWord]
  | succ i ih =>
    have hIndex : m+(i+1)*s = m+s+i*s := by rw [Nat.add_mul, Nat.one_mul]; omega
    have step := ih (m := m+s) (fun j k hk hk' => hT j k (by omega) (by omega))
      (fun j => a j.succ)
    rw [newtonReadWord, List.ofFn_succ, List.prod_cons, pow_succ', hIndex]
    exact movingCoreBound_mul hP (hT (a 0) m le_rfl (by omega)) step

theorem newton_read_word_bound {T : Fin d → EndE} {P : ℝ} (hP : 0 ≤ P)
    {m i : ℕ} (hT : ∀ j k, m ≤ k → k < m+i → movingCoreBound (T j) k (k+1) P)
    (a : Fin i → Fin d) :
    movingCoreBound (newtonReadWord T a) m (m+i) (P^i) := by
  simpa only [Nat.mul_one] using
    newton_read_word_bound_step hP Nat.one_pos (by simpa only [Nat.mul_one] using hT) a

theorem newton_read_layer_bound_step {T : Fin d → EndE} {P : ℝ} (hP : 0 ≤ P)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {m i s : ℕ} {M : ℝ} (hs : 0 < s)
    (hT : ∀ j k, m ≤ k → k < m+i*s → movingCoreBound (T j) k (k+s) P)
    (hJet : ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    movingCoreBound (newtonReadLayer g x T i) m (m+i*s) ((d:ℝ)^i * (M * P^i)) := by
  have size : (d:ℝ)^i * (M * P^i) = ∑ _ : Fin i → Fin d, M * P^i := by
    simp
  rw [size, newtonReadLayer]
  apply movingCoreBound_sum
  intro a _
  have hc : ‖(newtonReadCoefficient g x i a : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_newtonReadCoefficient_le ..).trans hJet
  exact movingCoreBound_mono (mul_le_mul_of_nonneg_right hc (pow_nonneg hP i))
    (movingCoreBound_smul _ (newton_read_word_bound_step hP hs hT a))

theorem newton_read_layer_bound {T : Fin d → EndE} {P : ℝ} (hP : 0 ≤ P)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {m i : ℕ} {M : ℝ}
    (hT : ∀ j k, m ≤ k → k < m+i → movingCoreBound (T j) k (k+1) P)
    (hJet : ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    movingCoreBound (newtonReadLayer g x T i) m (m+i) ((d:ℝ)^i * (M * P^i)) := by
  simpa only [Nat.mul_one] using
    newton_read_layer_bound_step hP Nat.one_pos (by simpa only [Nat.mul_one] using hT) hJet

end QG.Scalar.Fields
