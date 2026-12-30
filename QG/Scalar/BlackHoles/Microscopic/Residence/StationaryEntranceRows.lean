import QG.Scalar.BlackHoles.Microscopic.Residence.OccupiedResidenceCapacity
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalSelection

/-! One test list contains the occupied half-net and all original
microscopic basis directions. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix

namespace QG.Scalar.Microscopic

open StationaryFirstZeroTrace StationaryFirstZeroSelection StationaryFirstZeroEffect

/-- Extend the occupied row list by the fixed microscopic basis. -/
def entranceTestRows {D : ℕ} {ι : Type} (rows : ι → (Dits D).E) :
    ι ⊕ Fin D → (Dits D).E := Sum.elim rows ket

theorem entranceTestRows_norm {D : ℕ} {ι : Type} {rows : ι → (Dits D).E}
    (h : ∀ i, ‖rows i‖ = 1) (i : ι ⊕ Fin D) : ‖entranceTestRows rows i‖ = 1 := by
  cases i with
  | inl i => exact h i
  | inr i => exact (EuclideanSpace.basisFun (Fin D) ℂ).norm_eq_one i

/-- The same strict occupied entropy gap pays for the extra complete
basis at the smaller of the two first-hit input tolerances. -/
theorem eventually_entranceTestRows_budget {δ ρ a : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ (d : Mesh s) (m k : ℕ) (entropy : ℝ),
      ρ ≤ d.rate → a * r j ≤ mass s m →
      (k : ℝ) ≤ Real.exp entropy → entropy + δ * (r j)^2 ≤ d.rate * mass s m ^ 2 →
      ((5 ^ k : ℕ) : ℝ) + (dimension d m : ℝ) ≤ (dimension d m : ℝ) *
        Real.exp ((dimension d m : ℝ) * (r j ^ (-6 : ℝ) * stationaryResidenceThreshold (r j)) / 32) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hR.eventually_ge_atTop 4,
    eventually_occupiedResidence_halfNet_budget hδ (p := 7) (by norm_num),
    eventually_stationaryResidence_dimension_budget_power hρ ha (show (0 : ℝ) < 1 by norm_num)
      (fraction := 1/4) (by norm_num) (by norm_num) (p := 6) (by norm_num) 1] with
    j hRⱼ hb hd s hs d m k entropy hr hm hk hgap
  let R := r j
  let D : ℝ := dimension d m
  let t := stationaryResidenceThreshold R
  let A := D * (R ^ (-6 : ℝ) * t) / 32
  have hR₀ : 0 < R := by linarith
  obtain ⟨hD, _, hdim⟩ := hd s hs d m hr (by simpa only [Real.rpow_one] using hm)
  rw [hs] at hdim
  have hD₁ : 1 ≤ D := Nat.one_le_cast.mpr hD
  have hA₀ : 0 ≤ A := by dsimp only [A, t, stationaryResidenceThreshold]; positivity
  have he : D * Real.exp (-A) ≤ R⁻¹ := by
    calc
      _ = D * Real.exp (-D * (R ^ (-6 : ℝ) * (1/4 * t)) / 8) := by
        congr 2
        dsimp only [A]
        ring
      _ ≤ _ := by simpa only [Real.rpow_neg_one] using hdim
  have hexp : 4 ≤ Real.exp A := calc
    _ ≤ R := hRⱼ
    _ ≤ Real.exp A := by
      have h₁ : Real.exp (-A) ≤ R⁻¹ :=
        (le_mul_of_one_le_left (Real.exp_nonneg _) hD₁).trans he
      rw [Real.exp_neg] at h₁
      exact (inv_le_inv₀ (Real.exp_pos _) hR₀).mp h₁
  have hhalf : 2 ≤ Real.exp (A/2) := by
    have heq : Real.exp A = Real.exp (A/2)^2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heq] at hexp
    exact (sq_le_sq₀ (by norm_num) (Real.exp_nonneg _)).mp (by norm_num; exact hexp)
  have hbound : D * Real.exp (D * (R ^ (-7 : ℝ) * t) / 32) ≤ D * Real.exp (A/2) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [show (-7 : ℝ) = -6 + -1 by norm_num, Real.rpow_add hR₀, Real.rpow_neg_one,
      show D * ((R ^ (-6 : ℝ) * R⁻¹) * t) / 32 = A * R⁻¹ by dsimp only [A]; ring, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hR₀ (by norm_num)).2 (by linarith)) hA₀
  calc
    _ ≤ D * Real.exp (A/2) + D := add_le_add ((hb s hs d m k entropy hk hgap).trans hbound) le_rfl
    _ = D * (Real.exp (A/2) + 1) := by ring
    _ ≤ D * (Real.exp (A/2) * Real.exp (A/2)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith only [hhalf, mul_nonneg (show 0 ≤ Real.exp (A/2) - 2 by linarith)
        (Real.exp_nonneg (A/2))]
    _ = _ := by
      rw [← Real.exp_add, show A/2 + A/2 = A by ring]

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {F : Barrier} {d : Mesh s} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)
  (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
  (z : MixerTuple (fun j : J => dimension d j.val))

/-- A bound on the extended tests applies to the original occupied rows
with the same installed matrices. -/
theorem entranceTestRows_restrict {ι : Type} [Fintype ι] [Nonempty ι]
    (N : ℕ) (rows : ι → (Dits (dimension d root.val)).E) :
    logicalMenuError x H A root (F := F) G E J hJ rows z ≤
      logicalMenuError x H A root (F := F) G E J hJ (entranceTestRows rows) z ∧
    survivalMenuError A root (F := F) G E N J hJ rows z ≤
      survivalMenuError A root (F := F) G E N J hJ (entranceTestRows rows) z := by
  constructor
  · unfold logicalMenuError logicalResidenceError
    apply Finset.sup'_le
    intro i _
    let test (a : ι ⊕ Fin (dimension d root.val)) :=
      let u := WithLp.ofLp (entranceTestRows rows a)
      (dotProduct (star u) (effect x H (installTuple G (restrictMenuTuple J hJ z)) A F E
        root.val (root.val + 1) *ᵥ u)).re
    exact Finset.le_sup' test (Finset.mem_univ (Sum.inl i))
  · unfold survivalMenuError logicalSurvivalError
    apply Finset.sup'_le
    intro i _
    let test (a : ι ⊕ Fin (dimension d root.val)) :=
      let u := WithLp.ofLp (entranceTestRows rows a)
      (dotProduct (star u) (survivalEffect A root (F := F) G E (N+1)
        (restrictMenuTuple J hJ z) *ᵥ u)).re
    exact Finset.le_sup' test (Finset.mem_univ (Sum.inl i))

end QG.Scalar.Microscopic
