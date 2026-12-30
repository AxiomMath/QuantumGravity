import QG.Scalar.Fields.Returns.Sharp.SharpRowBin

/-! A fixed-annulus tensor spectator excludes both copies of the body rows. -/
noncomputable section

open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

/-- Scalar legs of a soft body are below the marker frequency forced by a
tensor spectator with a fixed positive frequency lower bound. -/
def sharpSpectator {n : ℕ} (c : Constants) (δ : ℝ) (k : Shell n) (σ : Spins n) : Prop :=
  (∀ j, σ j = sc → frequency c (k j) < δ^2/2) ∧
  ∃ j, σ j ≠ sc ∧ δ ≤ frequency c (k j)

private theorem marker_lower {a h : ℝ} (ha : 1 ≤ a) (copy : Bool)
    (hm : Body.marker a copy h ≠ 0) : (19/20 : ℝ)*a^(-1/2 : ℝ) ≤ h := by
  have ha₀ : 0 < a := by linarith
  have harg : |20*a^(3/4 : ℝ) * (h-a^(-1/2 : ℝ) -
      if copy then a^(-3/4 : ℝ)/2 else 0)| < 1 := by
    by_contra! hh
    apply hm
    rw [Body.marker, baseBump, ite_eq_right (not_lt_of_ge hh)]
  have hp : 0 < 20*a^(3/4 : ℝ) := by positivity
  have hε : (20*a^(3/4 : ℝ))⁻¹ ≤ a^(-1/2 : ℝ)/20 := by
    rw [mul_inv, ← Real.rpow_neg ha₀.le, show -(3/4 : ℝ) = -3/4 by ring, div_eq_mul_inv,
      mul_comm (20:ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)) (by positivity)
  have hshift : 0 ≤ (if copy then a^(-3/4 : ℝ)/2 else 0) := by split <;> positivity
  have hl := (abs_lt.mp harg).1
  have hb : -(20*a^(3/4 : ℝ))⁻¹ < h-a^(-1/2 : ℝ) -
      (if copy then a^(-3/4 : ℝ)/2 else 0) := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    rw [neg_mul, inv_mul_cancel₀ hp.ne', mul_comm]
    exact hl
  linarith

private theorem body_tensor_upper {c : Constants} {b : Radius} (p : Body.Calibration b)
    {n : ℕ} {a : ℝ} (ha : 1 ≤ a) {copy hard : Bool}
    {q : Space3} {k : Shell n} {σ : Spins n} (hrow : Body.row p c a copy hard q k σ)
    {i : Fin n} (hi : σ i ≠ sc) : frequency c (k i) ≤ a^(-1/4 : ℝ) := by
  have hc := hrow.2.2.2.2.1 i
  rcases hc with h | h | h
  · exact h.2.trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
  · exact h.2
  · exact (hi h.1).elim

/-- No positive-price row on either copy can contain the soft scalar packet
with a tensor spectator in the fixed annulus. The argument permits every
scale at least one, including scales different from the packet's own. -/
theorem sharpSpectator_sectionWave_zero {c : Constants} {x : Realized c}
    {b : Radius} (p : Body.Calibration b) {n : ℕ} {a δ : ℝ}
    (ha : 1 ≤ a) (hδ : 0 < δ) (copy hard : Bool) (U : Set ℝ)
    (g : Space3 → Sector n) (k : Shell (n+3)) (σ : Spins (n+3))
    (hs : sharpSpectator c δ k σ) :
    Body.sectionWave p x a copy hard U g k σ = 0 := by
  unfold Body.sectionWave
  apply Finset.sum_eq_zero
  intro τ _
  dsimp only
  let y := fun i : Fin 3 => τ (Fin.natAdd n i)
  let z := fun i : Fin n => τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, k (y i)
  by_cases h : (∀ i, σ (y i) = sc) ∧ Body.row p c a copy hard q (k ∘ z) (σ ∘ z) ∧
      Body.price p c a hard (k ∘ z) ∈ U
  · rw [ite_eq_left h]
    obtain ⟨j,hj,hdj⟩ := hs.2
    have ht : δ ≤ a^(-1/4 : ℝ) := by
      have ht₀ (i : Fin (n+3)) (he : τ i = j) : δ ≤ a^(-1/4 : ℝ) := by
        refine Fin.addCases (fun l h₁ => ?_) (fun l h₁ => ?_) i he
        · have hh : z l = j := h₁
          have ht' := body_tensor_upper p ha h.2.1 (i := l) (by simpa [hh] using hj)
          exact hdj.trans (by simpa only [Function.comp_apply, hh] using ht')
        · exact (hj ((congrArg σ h₁).symm.trans (h.1 l))).elim
      exact ht₀ (τ.symm j) (τ.apply_symm_apply j)
    have hsq : δ^2 ≤ a^(-1/2 : ℝ) := by
      have hr := pow_le_pow_left₀ hδ.le ht 2
      have he : (a ^ (-1/4 : ℝ)) ^ (2 : ℕ) = a^(-1/2 : ℝ) := by
        calc
          _ = (a ^ (-1/4 : ℝ)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
          _ = _ := by rw [← Real.rpow_mul (by linarith : 0 ≤ a)]; norm_num
      exact hr.trans_eq he
    have hz : Body.marker a copy (frequency c (k (y 0))) = 0 := by
      by_contra hm
      have hl := marker_lower ha copy hm
      have hh := hs.1 (y 0) (h.1 0)
      linarith [sq_nonneg δ]
    rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) hz, Complex.ofReal_zero, zero_mul]
  · rw [ite_eq_right h]

/-- The actual table rows annihilate vectors supported on the excluded
shells, including their closed span and both marker copies. -/
theorem sharpSpectator_row_annihilation {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p)
    {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (copy : Bool) : M.P copy v = 0 := by
  let J := innerSL ℂ v
  let A := {u : x.H.E | ∃ m ≥ M.first, ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ k, k ≠ n+3 → x.F.wave k u =ᵐ[volume] 0) ∧
    x.F.wave (n+3) u =ᵐ[volume] Body.sectionWave p x ((m:ℝ)^4) copy hard univ g}
  have hclosed : IsClosed (J.ker : Set x.H.E) := J.isClosed_ker
  have hA : A ⊆ J.ker := by
    rintro u ⟨m, hm, n, g, hard, hz, hw⟩
    change ⟪v,u⟫_ℂ = 0
    let S : QG.Boson.Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
    rw [sector_only_pairing S hz]
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hv (n+3), hw] with k hk hu
    apply Finset.sum_eq_zero
    intro σ _
    change conj (x.F.wave (n+3) v k σ) * x.F.wave (n+3) u k σ = 0
    by_cases he : x.F.wave (n+3) v k σ = 0
    · simp [he]
    · rw [congrFun hu σ, sharpSpectator_sectionWave_zero p
        (one_le_pow₀ (by exact_mod_cast (Nat.le_of_lt (M.large.trans_le hm)))) hδ
        copy hard univ g k σ (hk σ he), mul_zero]
  have hspan : Body.spanAt p x M.first copy univ ⊆ J.ker :=
    closure_minimal (Submodule.span_le.mpr hA) hclosed
  have hvp : ⟪v, M.P copy v⟫_ℂ = 0 := by
    apply hspan
    rw [← (M.rows copy).2]
    exact ⟨v,rfl⟩
  have he : ⟪M.P copy v, M.P copy v⟫_ℂ = ⟪v, M.P copy v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (M.rows copy).1.1.adjoint_eq]
    exact congrArg (fun u => ⟪v,u⟫_ℂ) (DFunLike.congr_fun (M.rows copy).1.2 v)
  exact inner_self_eq_zero.mp (he.trans hvp)

end QG.Scalar.Fields
