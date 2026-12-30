import QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases
import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalCapacity
import QG.Scalar.BlackHoles.Barriers.RadialWaves.MonopoleComparison

/-! Collective transmission at the actual scalar monopole barrier. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

private theorem monopoleGamma_mem (F : Barrier) {z : ℝ} (hz : 0 < z) :
    Γ F .scalar 0 z ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨f, hf, _⟩ := F.solutions .scalar 0 (fun h => (h rfl).elim) z hz
  change 0 ≤ Γ F .scalar 0 z ∧ Γ F .scalar 0 z ≤ 1
  refine ⟨sq_nonneg _, ?_⟩
  have hA : 1 ≤ ‖f.A‖ ^ 2 := by linarith only [f.flux, sq_nonneg ‖f.B‖]
  rw [Γ, hf, norm_inv, inv_pow]
  exact inv_le_one_of_one_le₀ hA

private theorem monopoleGamma_loss (F : Barrier) {L z : ℝ} (hL : 0 < L) (hz : L ≤ z) :
    1 - Γ F .scalar 0 z ≤ (16 * L ^ 2)⁻¹ := by
  have hz₀ : 0 < z := hL.trans_le hz
  have h₁ := QG.Scalar.Barriers.gamma_monopole_static F hz₀
  have he : 1 - 16 * z ^ 2 / (1 + 16 * z ^ 2) = (1 + 16 * z ^ 2)⁻¹ := by
    field_simp
    ring
  calc
    1 - Γ F .scalar 0 z ≤ 1 - 16 * z ^ 2 / (1 + 16 * z ^ 2) := sub_le_sub_left h₁ _
    _ = (1 + 16 * z ^ 2)⁻¹ := he
    _ ≤ (16 * L ^ 2)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      have h := pow_le_pow_left₀ hL.le hz 2
      linarith

private theorem one_sub_product_le {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∏ i ∈ S, p i) ≤ ∑ i ∈ S, (1 - p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi hS =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h₀ : 0 ≤ 1 - ∏ k ∈ S, p k :=
      sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ => (hp j).1) (fun j _ => (hp j).2))
    have hh := mul_le_of_le_one_left h₀ (hp i).2
    nlinarith only [hh, hS]

private theorem allTrigger_pair_product (F : Barrier) (s : IdleLaw.Setting) (m : ℕ)
    {n : ℕ} (a b : Fin n → ℕ) :
    allTrigger F m (∑ i, (Finsupp.single (monopole,a i) 1 +
      Finsupp.single (monopole,b i) 1)) s =
      ∏ i, Γ F .scalar 0 (mass s m * mass s (a i)) * Γ F .scalar 0 (mass s m * mass s (b i)) := by
  let γ (j : Bin) := Γ F j.1.type j.1.degree (mass s m * mass s j.2)
  let θ : IdleLaw.Word →+ Additive ℝ :=
    { toFun := fun ν => Additive.ofMul (ν.prod fun j k => γ j ^ k)
      map_zero' := by simp
      map_add' := by
        intro f g
        change (f + g).prod (fun j k => γ j ^ k) =
          f.prod (fun j k => γ j ^ k) * g.prod (fun j k => γ j ^ k)
        exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _) }
  have hsingle (j : ℕ) : θ (Finsupp.single (monopole, j) 1) =
      Additive.ofMul (Γ F .scalar 0 (mass s m * mass s j)) := by
    change (Finsupp.single (monopole, j) (1 : ℕ)).prod (fun j k => γ j ^ k) = Γ F .scalar 0 (mass s m * mass s j)
    simp [Finsupp.prod_single_index, γ, monopole]
  have h := map_sum θ (fun i : Fin n => Finsupp.single (monopole,a i) 1 +
    Finsupp.single (monopole,b i) 1) Finset.univ
  have hh := congrArg Additive.toMul h
  simp only [map_add, hsingle, toMul_sum, toMul_add, toMul_ofMul] at hh
  exact (show allTrigger F m _ s = (θ _).toMul from rfl).trans hh

/-- At a terminal word with `n` pairs and lower bound `L` on every
unit-mass barrier frequency, the omitted probability is at most
`2*n/(16*L^2)` on that exact word, with all bosonic repetitions. -/
theorem terminal_pair_trigger (F : Barrier) (s : IdleLaw.Setting) (m : ℕ) {n : ℕ}
    (a b : Fin n → ℕ) {L : ℝ} (hL : 0 < L)
    (ha : ∀ i, L ≤ mass s m * mass s (a i)) (hb : ∀ i, L ≤ mass s m * mass s (b i)) :
    let ν : IdleLaw.Word := ∑ i : Fin n, (Finsupp.single (monopole,a i) 1 + Finsupp.single (monopole,b i) 1)
    allTrigger F m ν s ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - allTrigger F m ν s ≤ 2 * n / (16 * L ^ 2) := by
  dsimp only
  rw [allTrigger_pair_product]
  let A (i : Fin n) := Γ F .scalar 0 (mass s m * mass s (a i))
  let B (i : Fin n) := Γ F .scalar 0 (mass s m * mass s (b i))
  have hA (i : Fin n) := monopoleGamma_mem F (hL.trans_le (ha i))
  have hB (i : Fin n) := monopoleGamma_mem F (hL.trans_le (hb i))
  have hAB (i : Fin n) : A i * B i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hA i).1 (hB i).1, (mul_le_of_le_one_left (hB i).1 (hA i).2).trans (hB i).2⟩
  refine ⟨⟨Finset.prod_nonneg fun i _ => (hAB i).1,
    Finset.prod_le_one₀ (fun i _ => (hAB i).1) (fun i _ => (hAB i).2)⟩, ?_⟩
  calc
    _ ≤ ∑ i : Fin n, (1 - A i * B i) := one_sub_product_le _ _ hAB
    _ ≤ ∑ _ : Fin n, 2 * (16 * L ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ : 1 - A i ≤ (16 * L ^ 2)⁻¹ := monopoleGamma_loss F hL (ha i)
      have h₂ : 1 - B i ≤ (16 * L ^ 2)⁻¹ := monopoleGamma_loss F hL (hb i)
      have h₃ := mul_le_of_le_one_left (sub_nonneg.mpr (hB i).2) (hA i).2
      change A i * (1 - B i) ≤ 1 - B i at h₃
      nlinarith only [h₁, h₂, h₃]
    _ = _ := by simp [div_eq_mul_inv]; ring

private theorem floor_price (m n : ℕ) : ⌊(m : ℝ) / n⌋ = (m / n : ℕ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]

/-- A terminal word on the canonical grid has the energy floor from
its adjacent pair sums and the literal 40–45 percent low-member window. -/
theorem terminal_trigger (F : Barrier) {s : IdleLaw.Setting} (d : Mesh s) (m : ℕ)
    {ν : IdleLaw.Word} (hν : terminal d m ν) (hspace : 0 < spacing s)
    {L : ℝ} (hL : 0 < L)
    (hband : L ≤ (2/5) * mass s m * mass s (m / (terminalSize d / 2))) :
    allTrigger F m ν s ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - allTrigger F m ν s ≤ 2 * (terminalSize d / 2 : ℕ) / (16 * L ^ 2) := by
  obtain ⟨_, a, b, hpairs, rfl⟩ := hν
  let n := terminalSize d / 2
  have hm : 0 ≤ mass s m := mul_nonneg (Nat.cast_nonneg _) hspace.le
  have hround : ⌊(m : ℝ) / n⌋ = (m / n : ℕ) := by
    exact floor_price m n
  have hq : 0 < mass s (m / n) := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2:ℝ) / 5 * mass s m by positivity) h
    linarith
  have hp (i : Fin n) : (m / n : ℕ) ≤ a i + b i := by
    have h := (hpairs i).1.1
    rw [hround, Int.cast_natCast] at h
    exact_mod_cast h
  have hp₀ (i : Fin n) : 0 < ((a i + b i : ℕ) : ℝ) := by
    have hu : 0 < ((m / n : ℕ) : ℝ) := pos_of_mul_pos_left hq hspace.le
    exact hu.trans_le (by exact_mod_cast hp i)
  have ha (i : Fin n) := (le_div_iff₀ (hp₀ i)).mp (hpairs i).2.1
  have hb (i : Fin n) := (div_le_iff₀ (hp₀ i)).mp (hpairs i).2.2
  have hmono {k : ℕ} (hk : (2/5 : ℝ) * (m / n : ℕ) ≤ k) : L ≤ mass s m * mass s k := by
    apply hband.trans
    unfold IdleLaw.mass
    calc
      _ = (m : ℝ) * spacing s * ((2/5 : ℝ) * (m / n : ℕ) * spacing s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hspace.le) hm
  apply terminal_pair_trigger F s m a b hL
  · intro i
    apply hmono
    have hh : ((m / n : ℕ) : ℝ) ≤ (a i : ℝ) + b i := by exact_mod_cast hp i
    have ht := ha i
    push_cast at ht
    linarith
  · intro i
    apply hmono
    have hh : ((m / n : ℕ) : ℝ) ≤ (a i : ℝ) + b i := by exact_mod_cast hp i
    have hz := hp₀ i
    have ht := hb i
    push_cast at hz ht
    linarith

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def terminalTransmit (t : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun a => (Real.sqrt (t a) : ℂ)

/-- The whole successful word uses one outgoing port per resident axis.
The injection `terminalWordBank_of_bound` supplies the distinct port labels. -/
def terminalContact (t : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  phasedContact (terminalTransmit t) 1

omit [Fintype ι] in
private theorem terminalTransmit_rows (t : ι → ℝ) (r i j : ι)
    (hi : terminalTransmit t r i ≠ 0) (hj : terminalTransmit t r j ≠ 0) : i = j := by
  have hi' : r = i := by by_contra h; exact hi (Matrix.diagonal_apply_ne _ h)
  have hj' : r = j := by by_contra h; exact hj (Matrix.diagonal_apply_ne _ h)
  exact hi'.symm.trans hj'

theorem terminalContact_unitary (t : ι → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    terminalContact t ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ ∧ (terminalContact t)ᵀ = terminalContact t := by
  refine phasedContact_unitary _ (terminalTransmit_rows t) (fun i => ?_) (one_mem _)
  have hsum : (∑ k, ‖terminalTransmit t k i‖ ^ 2) = ‖terminalTransmit t i i‖ ^ 2 :=
    Finset.sum_eq_single i (fun k _ hk => by simp [terminalTransmit, Matrix.diagonal_apply_ne _ hk])
      (fun h => False.elim (h (Finset.mem_univ _)))
  rw [hsum, terminalTransmit, Matrix.diagonal_apply_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ht i).1]
  exact (ht i).2

theorem terminalContact_outgoing (t : ι → ℝ) (i j : ι) :
    terminalContact t (.inr i) (.inl j) = if i = j then (Real.sqrt (t i) : ℂ) else 0 := by
  rw [terminalContact, phasedContact_nonzero_read _ _ (terminalTransmit_rows t), Matrix.mul_one]
  exact Matrix.diagonal_apply _ i j

theorem terminalContact_vacuum (t : ι → ℝ) {i j : ι} (h : i ≠ j) :
    terminalContact t (.inl i) (.inl j) = 0 := by
  have he := phasedContact_zero_read (terminalTransmit t) (1 : Matrix ι ι ℂ)
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at he
  exact (congrArg (fun A : Matrix ι ι ℂ => A i j) he).trans (Matrix.diagonal_apply_ne _ h)

end Matrix

end QG.Scalar.Microscopic
