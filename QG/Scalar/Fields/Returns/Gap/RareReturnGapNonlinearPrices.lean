import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearRate

/-! The explicit comoving free-word coefficients have subpower growth. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

private theorem freePrice_add {F G : ℝ → ℝ} (hF : subpower atTop id F 0)
    (hG : subpower atTop id G 0) : subpower atTop id (fun L => F L + G L) 0 := by
  intro ε hε
  have hε' : 0 < ε/2 := half_pos hε
  filter_upwards [hF (ε/2) hε', hG (ε/2) hε', eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hε').eventually_ge_atTop 2] with L hFL hGL hL hLarge
  simp only [id_eq, zero_add] at hFL hGL ⊢
  calc
    |F L + G L| ≤ |F L| + |G L| := abs_add_le _ _
    _ ≤ L^(ε/2) + L^(ε/2) := add_le_add hFL hGL
    _ = 2 * L^(ε/2) := by ring
    _ ≤ L^(ε/2) * L^(ε/2) := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (by positivity) _)
    _ = L^ε := by rw [← Real.rpow_add (by positivity), add_halves]

private theorem freePrice_finset {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ I, subpower atTop id (F i) 0) :
    subpower atTop id (fun L => ∑ i ∈ I, F i L) 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Finset.sum_empty] using radialSubpower_const 0
  | insert i I hi IH =>
    simp only [Finset.sum_insert hi]
    exact freePrice_add (hF i (Finset.mem_insert_self _ _))
      (IH fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem freePrice_nat {F : ℝ → ℝ} (hF : subpower atTop id F 0)
    (h₀ : ∀ L, 0 ≤ F L) (m : ℕ) : subpower atTop id (fun L => (F L)^m) 0 := by
  simp only [← Real.rpow_natCast]
  exact radialSubpower_rpow (Nat.cast_nonneg m) hF (Eventually.of_forall h₀)

/-- Both explicit prices in the phase-corrected freely transported word
are subpower for a fixed annulus and fixed incident norm bound. -/
theorem rareReturn_gapNonlinear_free_coefficients (C : ℕ → ℝ) (K₀ τ N : ℝ)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    let H L := rareReturn_annularLog δ L
    let r L := δ/(2*H L)
    let R L := 2*(1+M)*H L
    let D L := ∑ m ∈ Finset.range 4, C m *
      ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
      Real.sqrt ((4*Real.pi/3) * (R L+1)^3) * R L / Real.sqrt ((r L)^3) * (|τ| * N)
    let K L := K₀ * ((1+R L)^2 * (1+(r L)^(-3/4 : ℝ))) * (H L)^8 * |τ|^2 * N^3
    subpower atTop id D 0 ∧ subpower atTop id K 0 := by
  intro H r R D K
  have hH₁ (L : ℝ) : 1 ≤ H L := le_max_left _ _
  have hH₀ (L : ℝ) : 0 ≤ H L := zero_le_one.trans (hH₁ L)
  have hH : subpower atTop id H 0 := by
    have h := radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ
    change subpower atTop id (fun L => max 1 (1 * H L)) 0 at h
    simpa only [one_mul, max_eq_right (hH₁ _)] using h
  have hr₀ (L : ℝ) : 0 ≤ r L := by dsimp [r]; positivity [hH₀ L]
  have hR₀ (L : ℝ) : 0 ≤ R L := by dsimp [R]; positivity [hH₀ L]
  have hR : subpower atTop id R 0 := radialSubpower_mul (radialSubpower_const _) hH
  have hR₁ : subpower atTop id (fun L => 1 + R L) 0 := freePrice_add (radialSubpower_const 1) hR
  have hInv (p : ℝ) (hp : 0 ≤ p) : subpower atTop id (fun L => (r L)^(-p)) 0 := by
    have he (L : ℝ) : (r L)^(-p) = ((2/δ) * H L)^p := by
      rw [Real.rpow_neg_eq_inv_rpow]
      congr 1
      dsimp [r]
      rw [inv_div]
      ring
    simp only [he]
    exact radialSubpower_rpow hp (radialSubpower_mul (radialSubpower_const _) hH)
      (Eventually.of_forall fun L => by positivity [hH₀ L])
  have hA : subpower atTop id (fun L => 1 + (r L)^(-1/2 : ℝ)) 0 :=
    freePrice_add (radialSubpower_const 1) (by simpa only [neg_div] using hInv (1/2) (by norm_num))
  have hB : subpower atTop id (fun L => 1 + (r L)^(-3/4 : ℝ)) 0 :=
    freePrice_add (radialSubpower_const 1) (by simpa only [neg_div] using hInv (3/4) (by norm_num))
  have hBall : subpower atTop id (fun L => Real.sqrt ((4*Real.pi/3) * (R L+1)^3)) 0 := by
    simp only [Real.sqrt_eq_rpow, add_comm (R _) 1]
    exact radialSubpower_rpow (by norm_num)
      (radialSubpower_mul (radialSubpower_const _)
        (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) 3))
      (Eventually.of_forall fun L => by positivity [hR₀ L, Real.pi_pos])
  have hDiv : subpower atTop id (fun L => (Real.sqrt ((r L)^3))⁻¹) 0 := by
    have he (L : ℝ) : (Real.sqrt ((r L)^3))⁻¹ = (r L)^(-(3/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r L), ← Real.rpow_mul (hr₀ L),
        Real.rpow_neg (hr₀ L)]
      congr 2
      norm_num
    simpa only [he] using hInv (3/2) (by norm_num)
  constructor
  · apply freePrice_finset
    intro m hm
    simp only [div_eq_mul_inv]
    have hSq := freePrice_nat
      (radialSubpower_mul (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) (m+1)) hA)
      (fun L => by positivity [hR₀ L, hr₀ L]) 2
    exact radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
      (radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) hSq) hBall) hR) hDiv)
      (radialSubpower_const _)
  · exact radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
      (radialSubpower_mul (radialSubpower_const _)
        (radialSubpower_mul (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) 2) hB))
      (freePrice_nat hH hH₀ 8)) (radialSubpower_const _)) (radialSubpower_const _)

end QG.Scalar.Fields
