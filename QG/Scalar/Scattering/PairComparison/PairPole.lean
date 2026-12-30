import QG.Scalar.Scattering.PairComparison.PairSplit

/-! A simple-pole bound for the actual four-leg mixed-derivative tree, with
arbitrary spin labels. It includes both simultaneous complementary currents. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

local notation "I₄" => PairIndex 2 2

private theorem norm_propagator (a : ℝ) (V : Mode) :
    ‖deDonder a V‖ = ‖deDonder 1 V‖ / |a| := by
  rw [show deDonder a V = a⁻¹ • deDonder 1 V by simp only [deDonder, inv_one, one_smul]]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, div_eq_inv_mul]

private theorem pairParameters_bound (c : Constants) (m : ℝ) (hm : 0 < m) :
    ∃ D : ℝ, ∀ (u v : Angle) (i j : Spins 2),
      let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
      let d := r * (1 - r)
      let p := opposite m u.val
      let q := opposite m v.val
      let k := signedLegs p q
      let w := Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
      0 < d → ‖pairParameters c m (Real.sqrt d) k w‖ ≤ D := by
  obtain ⟨B, hB, hb⟩ := opposite_modes_bound m hm
  obtain ⟨C, hC, hc⟩ := pair_source_bound c B
  let D := max B (max (C / (m^2 / 2)) (max (2*m) (C / m^2)))
  have hD : 0 ≤ D := hB.trans (le_max_left _ _)
  refine ⟨D, ?_⟩
  intro u v i j r d p q k w hd
  have hx := Real.sqrt_pos.mpr hd
  have hk : ‖k‖ ≤ B := (hb u v i j).1
  have hw : ‖w‖ ≤ B := (hb u v i j).2
  let F (A : Finset I₄) := coefficient A (euler c ∘ partialTree c k w 0)
  have hF (A : Finset I₄) : ‖deDonder 1 (F A)‖ ≤ C := hc k w hk hw A
  have hreg : C / (m^2 / 2) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hslow : max (2*m) (C / m^2) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  simp only [pairParameters, Prod.norm_def, max_le_iff]
  refine ⟨hk.trans (le_max_left _ _), hw.trans (le_max_left _ _),
    (pi_norm_le_iff_of_nonneg hD).mpr ?_, (pi_norm_le_iff_of_nonneg hD).mpr ?_,
    (pi_norm_le_iff_of_nonneg hD).mpr ?_⟩
  · intro A
    split
    · rename_i ha
      rw [norm_propagator]
      exact (div_le_div₀ hC (hF A) (by positivity) ha).trans hreg
    · simpa only [norm_zero] using hD
  · intro A
    split
    · rename_i ha
      have ht : ‖∑ i ∈ A, k i‖ ≤ 2*m*Real.sqrt d :=
        opposite_small_transfer m hm u v A ha.1 ha.2
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le, ← div_eq_inv_mul]
      exact ((div_le_iff₀ hx).mpr ht).trans ((le_max_left _ _).trans hslow)
    · simpa only [norm_zero] using hD
  · intro A
    split
    · rename_i ha
      have ht : m^2*d ≤ |squareMass k A| := opposite_internal m hm u v A ha.1
      rw [norm_smul, Real.sq_sqrt hd.le, Real.norm_of_nonneg hd.le, norm_propagator]
      calc
        _ ≤ d * (C / (m^2*d)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ hC (hF A) (by positivity) ht) hd.le
        _ = C / m^2 := by field_simp
        _ ≤ D := (le_max_right _ _).trans hslow
    · simpa only [norm_zero] using hD

theorem angle_fraction (u v : Angle) :
    let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
    |⟪u.val, v.val⟫_ℝ| ≤ 1 ∧ r * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := by
  have h : |⟪u.val, v.val⟫_ℝ| ≤ 1 := by
    simpa only [mem_sphere_zero_iff_norm.mp u.property,
      mem_sphere_zero_iff_norm.mp v.property, one_mul] using abs_real_inner_le_norm u.val v.val
  intro r
  have h₀ : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp h).2]
  have h₁ : r ≤ 1 := by dsimp [r]; linarith [(abs_le.mp h).1]
  exact ⟨h, mul_nonneg h₀ (sub_nonneg.mpr h₁),
    (mul_le_of_le_one_right h₀ (sub_le_self _ h₀)).trans h₁⟩

/-- At each positive rest mass a single constant controls all spin labels
and both angular endpoints, including the totalized tree at d = 0. -/
theorem pair_tree_pole (c : Constants) (m : ℝ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Angle) (i j : Spins 2),
      let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
      (r * (1 - r)) * ‖treeEntry c (opposite m u.val) (opposite m v.val) i j‖ ≤ C := by
  obtain ⟨D, hD⟩ := pairParameters_bound c m hm
  obtain ⟨C, hC, hP⟩ := pairProfile_bound c D
  refine ⟨C, hC, ?_⟩
  intro u v i j r
  let d := r * (1 - r)
  have hd : d ∈ Set.Icc (0 : ℝ) 1 := (angle_fraction u v).2
  rcases hd.1.eq_or_lt with hzero | hpos
  · change d * _ ≤ C
    rwa [← hzero, zero_mul]
  have hx := Real.sqrt_pos.mpr hpos
  have hx₁ : Real.sqrt d ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hd.2⟩)
  have he := hP _ (hD u v i j hpos) (Real.sqrt d) ⟨hx.le, hx₁⟩
  rw [pairProfile_tree c m _ hx.ne', norm_smul, Real.norm_of_nonneg (by positivity),
    show Real.sqrt d ^ 4 = d^2 by rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hd.1],
    Real.sq_sqrt hd.1, pow_two, mul_assoc, mul_comm C] at he
  exact (mul_le_mul_iff_right₀ hpos).mp he

end QG.Scalar.Scattering
