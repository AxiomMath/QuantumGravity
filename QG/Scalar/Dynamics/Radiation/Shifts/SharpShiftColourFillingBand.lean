import QG.Scalar.Scattering.Products.PoleRotation

/-! The radial filling band enlarged by every same-colour block it meets. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

private def colourAnnularRadii (d : ℕ) (J : ℕ → ℝ) (j : ℕ) : Set ℝ :=
  Icc (1/(24*(2 : ℝ)^(d+j)*wickVertexDyadicStageLength (J j))) (6/(2 : ℝ)^(d+j))

private def colourBlockMeets (d : ℕ) (J : ℕ → ℝ) (seed : Set ℝ) (block : ℕ) : Prop :=
  ∃ j, Nat.sqrt (d+j) = block ∧ (colourAnnularRadii d J j ∩ seed).Nonempty

def colourFillingRadii (d : ℕ) (J : ℕ → ℝ) (i : Fin 2) (seed : Set ℝ) : Set ℝ :=
  seed ∪ ⋃ j : ℕ,
    if Nat.sqrt (d+j) % 2 = i.val ∧ colourBlockMeets d J seed (Nat.sqrt (d+j)) then
      colourAnnularRadii d J j else ∅

theorem colourFillingRadii_measurable (d : ℕ) (J : ℕ → ℝ)
    (i : Fin 2) {seed : Set ℝ} (hSeed : MeasurableSet seed) :
    MeasurableSet (colourFillingRadii d J i seed) := by
  apply hSeed.union
  refine MeasurableSet.iUnion fun j => ?_
  split
  · exact measurableSet_Icc
  · exact MeasurableSet.empty

theorem colourFillingRadii_contains (d : ℕ) (J : ℕ → ℝ) (i : Fin 2) (seed : Set ℝ) :
    seed ⊆ colourFillingRadii d J i seed :=
  subset_union_left

/-- Selection uses the entire square block, so boundary dyads of the
filling band give no partially intersecting shell generator. -/
theorem colourFillingRadii_whole_blocks {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (i : Fin 2) (seed : Set ℝ) (j : ℕ) (hj : Nat.sqrt (d+j) % 2 = i.val) :
    let A := wickVertexDyadic_annulus ((2 : ℝ)^(d+j)) (wickVertexDyadicStageLength (J j))
    let B := {k : Space3 | ‖k‖ ∈ colourFillingRadii d J i seed}
    A ⊆ B ∨ Disjoint A B := by
  intro A B
  by_cases hs : colourBlockMeets d J seed (Nat.sqrt (d+j))
  · left
    intro k hk
    right
    exact mem_iUnion.mpr ⟨j, by rw [ite_eq_left ⟨hj,hs⟩]; exact hk⟩
  · right
    rw [disjoint_left]
    intro k hk hB
    change ‖k‖ ∈ colourFillingRadii d J i seed at hB
    rcases hB with hp | hu
    · exact hs ⟨j,rfl,‖k‖,hk,hp⟩
    · obtain ⟨j',hj'⟩ := mem_iUnion.mp hu
      split at hj'
      · rename_i hSelect
        have hNe : Nat.sqrt (d+j) ≠ Nat.sqrt (d+j') := fun he =>
          hs (he ▸ hSelect.2)
        have hDis := wickVertexDyadic_sameColourBlocks_disjoint hd J hJ hNe
          (hj.trans hSelect.1.symm)
        exact disjoint_left.mp hDis ⟨j,rfl,hk⟩ ⟨j',rfl,hj'⟩
      · exact hj'.elim

open private wickVertexDyadic_dyadicStageLength from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourSeparation

/-- A square-block enlargement of a bounded filling band costs a factor
controlled by the square root of the largest dyadic index it can meet. -/
theorem colourFillingRadii_enclosure (d : ℕ) (J : ℕ → ℝ)
    (hJ : ∀ j, 3 ≤ J j ∧ J j ≤ 1+Real.log (1+(2 : ℝ)^(d+j)))
    (i : Fin 2) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (N : ℕ) (hN : 6 / (2 : ℝ)^N < lo) :
    let M := 2*Nat.sqrt N
    let C := 144*(3+(N : ℝ)+M)*(2 : ℝ)^M
    colourFillingRadii d J i (Icc lo hi) ⊆ Icc (lo/C) (hi*C) := by
  intro M C x hx
  let L := 3+(N : ℝ)+M
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₁ : 1 ≤ C := by
    have hR : 1 ≤ (2 : ℝ)^M := one_le_pow₀ (by norm_num)
    have hL₁ : 1 ≤ 144*L := by
      dsimp only [L]
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M]
    exact one_le_mul_of_one_le_of_one_le hL₁ hR
  rcases hx with hxSeed | hxUnion
  · exact ⟨((div_le_iff₀ hC).mpr (le_mul_of_one_le_right hlo.le hC₁)).trans hxSeed.1,
      hxSeed.2.trans (le_mul_of_one_le_right (hlo.le.trans hhi) hC₁)⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hxUnion
  split at hj
  · rename_i hBlock
    obtain ⟨k,hk,y,hy,hySeed⟩ := hBlock.2
    let a := d+k
    let b := d+j
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (J j)
    have hℓ (j : ℕ) : 0 < ℓ j :=
      zero_lt_one.trans_le (wickVertexDyadic_stagePrice
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (hJ j).1 (hJ j).2).1
    change x ∈ Icc (1/(24*(2 : ℝ)^b*ℓ j)) (6/(2 : ℝ)^b) at hj
    change y ∈ Icc (1/(24*(2 : ℝ)^a*ℓ k)) (6/(2 : ℝ)^a) at hy
    have ha : a ≤ N := by
      by_contra! h
      have hUpper : 6/(2 : ℝ)^a ≤ 6/(2 : ℝ)^N :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) h.le)
      exact (not_lt_of_ge (hySeed.1.trans (hy.2.trans hUpper))) hN
    let m := Nat.sqrt a
    have hm : 2*m ≤ M := Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt ha)
    have hbSqrt : Nat.sqrt b = m := hk.symm
    have hSquare (p : ℕ) (hp : Nat.sqrt p = m) : m^2 ≤ p ∧ p ≤ m^2+2*m := by
      have hLow := Nat.sqrt_le' p
      have hHigh := Nat.lt_succ_sqrt' p
      rw [hp] at hLow hHigh
      rw [show (m+1)^2 = m^2+2*m+1 by ring] at hHigh
      omega
    have haSq := hSquare a rfl
    have hbSq := hSquare b hbSqrt
    have hab : a ≤ b+M := by omega
    have hba : b ≤ a+M := by omega
    have hPowAB : (2 : ℝ)^a ≤ (2 : ℝ)^b*(2 : ℝ)^M := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hab
    have hPowBA : (2 : ℝ)^b ≤ (2 : ℝ)^a*(2 : ℝ)^M := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hba
    have hℓk : ℓ k ≤ L :=
      (wickVertexDyadic_dyadicStageLength a (hJ k).1 (hJ k).2).trans (by
        dsimp only [L]
        have ha' : (a : ℝ) ≤ N := by exact_mod_cast ha
        linarith [Nat.cast_nonneg (α := ℝ) M])
    have hℓj : ℓ j ≤ L :=
      (wickVertexDyadic_dyadicStageLength b (hJ j).1 (hJ j).2).trans (by
        dsimp only [L]
        have hb : b ≤ N+M := by omega
        exact_mod_cast (show 3+b ≤ 3+N+M by omega))
    constructor
    · calc
        lo/C ≤ (6/(2 : ℝ)^a)/C := div_le_div_of_nonneg_right (hySeed.1.trans hy.2) hC.le
        _ = 1/(24*((2 : ℝ)^a*(2 : ℝ)^M)*L) := by
          dsimp only [C, L]
          field_simp
          ring
        _ ≤ 1/(24*(2 : ℝ)^b*ℓ j) := by
          apply one_div_le_one_div_of_le (by positivity [hℓ j])
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPowBA (by norm_num)) hℓj
            (hℓ j).le (by positivity)
        _ ≤ x := hj.1
    · calc
        x ≤ 6/(2 : ℝ)^b := hj.2
        _ = C/(24*((2 : ℝ)^b*(2 : ℝ)^M)*L) := by
          dsimp only [C, L]
          field_simp
          ring
        _ ≤ C/(24*(2 : ℝ)^a*ℓ k) := by
          apply div_le_div_of_nonneg_left hC.le (by positivity [hℓ k])
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPowAB (by norm_num)) hℓk
            (hℓ k).le (by positivity)
        _ = (1/(24*(2 : ℝ)^a*ℓ k))*C := by ring
        _ ≤ hi*C := mul_le_mul_of_nonneg_right (hy.1.trans hySeed.2) hC.le
  · exact hj.elim

end QG.Scalar.Dynamics.Radiation
