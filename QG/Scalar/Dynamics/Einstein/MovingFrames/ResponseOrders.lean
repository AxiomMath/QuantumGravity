import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn

/-! Equivalent formulation of the incident-scale prices with
one energy order at a time, absorbing constants at every order. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {p : ℕ → ℝ} {v : ℕ → H.E}

theorem ScaleColumn.order (h : ScaleColumn E s p v) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, E.graphBound m (v n) (s.L n^ε * p n * s.R n^m) := by
  obtain ⟨C,_,hb⟩ := h.2 m (ε/2) (half_pos hε)
  filter_upwards [hb,h.1,s.range,((tendsto_rpow_atTop (half_pos hε)).comp
    s.large).eventually_ge_atTop C] with n hn hp hr hc
  have hl := (zero_lt_one.trans_le hr.1).trans_le hr.2
  have hR := zero_le_one.trans hr.1
  change C ≤ s.L n^(ε/2) at hc
  refine bound_enlarge (hn m le_rfl) ?_
  rw [mul_comm _ (s.R n^m)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hl.le _)).trans_eq
      (by rw [← Real.rpow_add hl,add_halves])) hp) (pow_nonneg hR _)

theorem ScaleColumn.of_order (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (h : ∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      E.graphBound m (v n) (s.L n^ε * p n * s.R n^m)) :
    ScaleColumn E s p v := by
  refine ⟨hp,fun m ε hε => ⟨1,zero_le_one,?_⟩⟩
  filter_upwards [((Finset.range (m+1)).eventually_all).mpr (fun j _ => h j ε hε)]
    with n hn j hj
  rw [one_mul,mul_comm (s.R n^j)]
  exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Uniformity over dates follows by selecting a violating date whenever it exists. -/
theorem ScaleColumn.uniform_order {t : ℝ} {x : ℕ → ℝ → H.E}
    (h : ∀ q : ℕ → ℝ, (∀ n, q n ∈ Set.uIcc 0 t) →
      ScaleColumn E s p (fun n => x n (q n))) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ Set.uIcc 0 t, E.graphBound m (x n a) (s.L n^ε * p n * s.R n^m) := by
  classical
  let P (n : ℕ) (a : ℝ) := E.graphBound m (x n a) (s.L n^ε * p n * s.R n^m)
  have select (n : ℕ) : ∃ a ∈ Set.uIcc 0 t, P n a → ∀ b ∈ Set.uIcc 0 t, P n b := by
    by_cases hn : ∀ b ∈ Set.uIcc 0 t, P n b
    · exact ⟨0,Set.left_mem_uIcc,fun _ => hn⟩
    push Not at hn
    obtain ⟨b,hb,hbad⟩ := hn
    exact ⟨b,hb,fun hgood => (hbad hgood).elim⟩
  choose q hq hall using select
  exact ((h q hq).order m hε).mono hall

end QG.Scalar.Fields
