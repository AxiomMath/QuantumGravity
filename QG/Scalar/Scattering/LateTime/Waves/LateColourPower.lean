import QG.Scalar.Scattering.LateTime.Waves.LateColourBlock

/-! Iterate a spectator block with an explicit common leg floor.
For a starting floor at most 1/16 cubing it suffices at every step. -/

noncomputable section
open Set ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

/-- Power of the inverse initial floor paid by the first d cubics. -/
def lateColourCost : ℕ → ℕ
  | 0 => 0
  | d+1 => lateColourCost d + 18 * 3^d

theorem lateColourCost_mono : Monotone lateColourCost := by
  apply monotone_nat_of_le_succ
  intro d
  rw [lateColourCost]
  exact Nat.le_add_right _ _

theorem LateColourFlight.degree {H : Hilbert} {S : Sectors H}
    {n d k : ℕ} {a b δ η D : ℝ} {v : ℝ → H.E}
    (h : LateColourFlight S n a b (δ^(3^d)) η v (D/δ^lateColourCost d))
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hD : 0 ≤ D) (hdk : d ≤ k) :
    LateColourFlight S n a b (δ^(3^k)) η v (D/δ^lateColourCost k) := by
  exact h.mono (pow_le_pow_of_le_one hδ.1.le hδ.2
    (Nat.pow_le_pow_right (by decide : 0 < 3) hdk))
    (div_le_div_of_nonneg_left hD (pow_pos hδ.1 _)
      (pow_le_pow_of_le_one hδ.1.le hδ.2 (lateColourCost_mono hdk)))

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : ℕ → Op x.H}

/-- The constants do not depend on the finite shell prefix or on how
many cubics preceded this colour. -/
theorem late_colour_term (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (K k : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {n d : ℕ} {a b δ η D : ℝ}, δ ∈ Ioc (0 : ℝ) (1/16) →
      b ≤ 1 → η ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → ∀ {v : ℝ → x.H.E},
      LateColourFlight S n a b (δ^(3^d)) η v (D/δ^lateColourCost d) → ∀ I : Finset ℕ,
      let P := ∑ l ∈ I, w.datedShell S U l
      LateColourFlight S n a b (δ^(3^(d+k))) η (fun t => fastTreeColourTerm c S K k P (v t))
        (A*D/δ^lateColourCost (d+k)) := by
  obtain ⟨A,hA,hstep⟩ := late_colour_block p hF hs hd hU K
  let z := ((((-1 : ℝ)/c.hbar : ℝ) : ℂ)*Complex.I)^k / (k.factorial : ℂ)
  refine ⟨‖z‖*A^k,by positivity,?_⟩
  intro n d a b δ η D hδ hb hη hD v hv I P
  let G := fastTreeColourBlock S K P
  have hδ' : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hm (i : ℕ) : LateColourFlight S n a b (δ^(3^(d+i))) η
      (fun t => (G^i) (v t)) (A^i*D/δ^lateColourCost (d+i)) := by
    induction i with
    | zero => simpa only [Nat.add_zero, pow_zero, one_mul, one_apply_eq_self] using hv
    | succ i ih =>
      let m := d+i
      have hfloor : δ^(3^m) ∈ Ioc (0 : ℝ) 1 :=
        ⟨pow_pos hδ.1 _,pow_le_one₀ hδ.1.le hδ'⟩
      have hsmall : δ^(3^m) ≤ 1/16 :=
        (pow_le_of_le_one hδ.1.le hδ' (by positivity : 3^m ≠ 0)).trans hδ.2
      have hcube : δ^(3^(m+1)) ≤ (δ^(3^m))^2/16 := by
        rw [pow_succ (3 : ℕ), pow_mul, pow_succ _ 2, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      have hprice : A * (A^i*D/δ^lateColourCost m) / (δ^(3^m))^18 =
          A^(i+1)*D/δ^lateColourCost (m+1) := by
        rw [lateColourCost, pow_add, Nat.mul_comm 18, pow_mul, pow_succ A,
          ← mul_div_assoc, div_div]
        ring
      simp only [Nat.add_succ,pow_succ' G,mul_apply_eq_comp]
      exact (hstep hfloor hb hη ih I).mono hcube hprice.le
  have ht := (hm k).smul z
  rw [← mul_div_assoc,← mul_assoc] at ht
  simpa only [fastTreeColourTerm,smul_apply] using ht

end QG.Scalar.Scattering
