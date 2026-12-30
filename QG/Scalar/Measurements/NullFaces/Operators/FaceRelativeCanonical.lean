import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeFrame
import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeRegularized

/-! Reconcile the canonical support convention and supremum with finite tests. -/

noncomputable section
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory.RelativeVariational

open QG.ScalarModel QG.Witness

variable {H : Hilbert} {r s : State H}

private def activeNat (r : State H) : Active r ↪ ℕ :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem crossWeight_zero_right (r s : State H) (i j : ℕ) (h : s.vec j = 0) :
    crossWeight r s i j = 0 := by simp [crossWeight, h]

private theorem crossWeight_zero_left (r s : State H) (i j : ℕ) (h : r.vec i = 0) :
    crossWeight r s i j = 0 := by simp [crossWeight, h]

private theorem row_head_tail (G : FullFrame s) (i : ℕ) :
    let rest (j : G.index) :=
      if j ∈ Set.range G.active then 0 else ‖⟪G.basis j, r.vec i⟫_ℂ‖ ^ 2
    Summable rest ∧ (∑' j, crossWeight r s i j) + (∑' j, rest j) = wt r i := by
  let row (j : G.index) := ‖⟪G.basis j,r.vec i⟫_ℂ‖ ^ 2
  let head (j : G.index) := if j ∈ Set.range G.active then row j else 0
  let rest (j : G.index) := if j ∈ Set.range G.active then 0 else row j
  have hrow := (basisSquares G.basis (r.vec i)).summable
  have hhead : Summable head := Summable.of_nonneg_of_le
    (fun j => by unfold head; split <;> positivity)
    (fun j => by
      change head j ≤ row j
      unfold head
      split
      · exact le_rfl
      · exact sq_nonneg _) hrow
  have hrest : Summable rest := Summable.of_nonneg_of_le
    (fun j => by unfold rest; split <;> positivity)
    (fun j => by
      change rest j ≤ row j
      unfold rest
      split
      · exact sq_nonneg _
      · exact le_rfl) hrow
  have hadd : ∀ j, head j + rest j = row j := by
    intro j
    unfold head rest
    split <;> simp_all
  have hcross (j : Active s) : head (G.active j) = crossWeight r s i j := by
    simp only [head, ite_eq_left (Set.mem_range_self j), row, G.active_apply, crossWeight_right_active]
  have hs_active : HasSum (fun j : Active s => crossWeight r s i j) (∑' j, head j) := by
    have hz (j : G.index) (hj : j ∉ Set.range G.active) : head j = 0 := by
      simp only [head, ite_eq_right hj]
    exact ((G.active.injective.hasSum_iff hz).mpr hhead.hasSum).congr_fun fun j => (hcross j).symm
  have hs_full : HasSum (crossWeight r s i) (∑' j, head j) := by
    have hz (j : ℕ) (hj : j ∉ Set.range (activeNat s)) : crossWeight r s i j = 0 := by
      apply crossWeight_zero_right
      by_contra hn
      exact hj ⟨⟨j,hn⟩,rfl⟩
    exact ((activeNat s).injective.hasSum_iff hz).mp hs_active
  refine ⟨hrest, ?_⟩
  change (∑' j, crossWeight r s i j) + (∑' j, rest j) = _
  rw [hs_full.tsum_eq, ← hhead.tsum_add hrest]
  exact (hhead.add hrest).hasSum.unique ((basisSquares G.basis (r.vec i)).congr_fun
    fun j => hadd j)

private theorem row_active_entry (F : FullFrame r) (G : FullFrame s) (i : Active r) (j : G.index) :
    ‖⟪G.basis j,r.vec i⟫_ℂ‖ ^ 2 = overlap F G (F.active i) j * F.weight (F.active i) := by
  rw [F.weight_active, overlap, F.active_apply]
  conv_lhs => rw [← scale_unitColumn r i]
  rw [inner_smul_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    wt, mul_comm]

/-- The original column-mass support condition is exactly zero overlap from
the positive first spectral columns into zero second spectral weights. -/
theorem contained_iff_frame_support (F : FullFrame r) (G : FullFrame s) :
    contained r s ↔ ∀ i j, 0 < F.weight i → G.weight j = 0 → overlap F G i j = 0 := by
  constructor
  · intro h i j hi hj
    obtain ⟨a,rfl⟩ := (F.weight_pos_iff i).mp hi
    have hnot : j ∉ Set.range G.active := by
      intro hj'
      have hh := (G.weight_pos_iff j).mpr hj'
      exact hh.ne' hj
    let rest (k : G.index) := if k ∈ Set.range G.active then 0 else ‖⟪G.basis k,r.vec a⟫_ℂ‖ ^ 2
    obtain ⟨hs, hh⟩ := row_head_tail (r := r) G a
    change Summable rest at hs
    change (∑' j, crossWeight r s a j) + (∑' k, rest k) = wt r a at hh
    rw [h a, add_eq_left] at hh
    have hz (k : G.index) : 0 ≤ rest k := by unfold rest; split <;> positivity
    have hj0 := hs.le_tsum j (fun k _ => hz k)
    rw [hh] at hj0
    simp only [rest, ite_eq_right hnot, row_active_entry F G] at hj0
    exact (mul_eq_zero.mp (le_antisymm hj0
      (mul_nonneg (overlap_nonneg F G _ _) hi.le))).resolve_right hi.ne'
  · intro h i
    let rest (j : G.index) := if j ∈ Set.range G.active then 0 else ‖⟪G.basis j,r.vec i⟫_ℂ‖ ^ 2
    obtain ⟨_, hh⟩ := row_head_tail (r := r) G i
    change (∑' j, crossWeight r s i j) + (∑' j, rest j) = wt r i at hh
    have hz (j : G.index) : rest j = 0 := by
      unfold rest
      split
      · rfl
      · rename_i hj
        by_cases hi : r.vec i = 0
        · simp [hi]
        · let a : Active r := ⟨i,hi⟩
          change ‖⟪G.basis j,r.vec a⟫_ℂ‖ ^ 2 = 0
          rw [row_active_entry F G, h _ _ ((F.weight_pos_iff _).mpr (Set.mem_range_self a))
            (G.weight_zero j hj), zero_mul]
    simpa only [hz, tsum_zero, add_zero] using hh

private theorem complete_log_series (F : FullFrame r) (G : FullFrame s)
    (h : ∀ i j, 0 < F.weight i → G.weight j = 0 → overlap F G i j = 0)
    (f : ℝ → ℝ≥0∞) (hf : f 0 = 0) :
    (∑' k : F.index × G.index, f (logTerm (F.weight k.1) (G.weight k.2) (overlap F G k.1 k.2))) =
      ∑' k : ℕ × ℕ, f (crossWeight r s k.1 k.2 * (Real.log (wt r k.1) - Real.log (wt s k.2))) := by
  let e := F.active.prodMap G.active
  let a := (activeNat r).prodMap (activeNat s)
  have hF (k : F.index × G.index) (hk : k ∉ Set.range e) :
      f (logTerm (F.weight k.1) (G.weight k.2) (overlap F G k.1 k.2)) = 0 := by
    by_cases h1 : k.1 ∈ Set.range F.active
    · have h2 : k.2 ∉ Set.range G.active := by
        rintro ⟨j,hj⟩
        obtain ⟨i,hi⟩ := h1
        exact hk ⟨(i,j), Prod.ext hi hj⟩
      rw [logTerm, h _ _ ((F.weight_pos_iff _).mpr h1) (G.weight_zero _ h2),
        zero_mul, zero_mul, hf]
    · rw [logTerm, F.weight_zero _ h1, mul_zero, zero_mul, hf]
  have hA (k : ℕ × ℕ) (hk : k ∉ Set.range a) :
      f (crossWeight r s k.1 k.2 * (Real.log (wt r k.1) - Real.log (wt s k.2))) = 0 := by
    by_cases h1 : r.vec k.1 = 0
    · rw [crossWeight_zero_left _ _ _ _ h1, zero_mul, hf]
    · have h2 : s.vec k.2 = 0 := by
        by_contra h2
        exact hk ⟨(⟨k.1,h1⟩,⟨k.2,h2⟩),rfl⟩
      rw [crossWeight_zero_right _ _ _ _ h2, zero_mul, hf]
  rw [tsum_ennreal_embedding e _ hF, tsum_ennreal_embedding a _ hA]
  apply tsum_congr
  rintro ⟨i,j⟩
  change f (logTerm (F.weight (F.active i)) (G.weight (G.active j))
    (overlap F G (F.active i) (G.active j))) =
      f (crossWeight r s (i : ℕ) (j : ℕ) * (Real.log (wt r i) - Real.log (wt s j)))
  simp only [logTerm, crossWeight_active F G, F.weight_active, G.weight_active]

set_option maxHeartbeats 600000 in
/-- For every supplied pair of diagonalizations, the positive complete-basis
series equals the original signed canonical diagonal expression. -/
theorem diagonalRelative_complete (F : FullFrame r) (G : FullFrame s) :
    diagonalRelative r s = ∑' k : F.index × G.index,
      spectralTerm (F.weight k.1) (G.weight k.2) (overlap F G k.1 k.2) := by
  by_cases h : contained r s
  · have hs := (contained_iff_frame_support F G).mp h
    have hseries := massRelative_series_supported
      (fun k : F.index × G.index => F.weight k.1) (fun k => G.weight k.2)
      (fun k => overlap F G k.1 k.2) (fun k => F.weight_nonneg k.1)
      (fun k => G.weight_nonneg k.2) (fun k => overlap_nonneg F G k.1 k.2)
      (fun k => hs k.1 k.2) (overlap_weight_sum_left F G) (overlap_weight_sum_right F G)
    rw [complete_log_series F G hs ENNReal.ofReal ENNReal.ofReal_zero,
      complete_log_series F G hs (fun x => ENNReal.ofReal (-x)) (by simp)] at hseries
    simpa only [diagonalRelative, ite_eq_left h] using hseries.symm
  · have hn : ¬ (∀ i j, 0 < F.weight i → G.weight j = 0 → overlap F G i j = 0) :=
      fun hs => h ((contained_iff_frame_support F G).mpr hs)
    push Not at hn
    obtain ⟨i,j,hi,hj,hij⟩ := hn
    rw [diagonalRelative, ite_eq_right h]
    exact (massRelative_series_support_failure _ _ _ (i,j) hi hj
      (lt_of_le_of_ne (overlap_nonneg F G i j) (Ne.symm hij))).symm

def canonicalFrame {ρ : State H} (r : {r // Diagonalizes ρ r}) : FullFrame r.val :=
  Classical.choice (fullFrame_exists r.val r.property.2)

/-- The supremum still runs over all original canonical diagonalizations.
Each of its terms is exhausted by finite regularized spectral tests. -/
theorem relative_finite_regularized (ρ σ : State H) :
    relative ρ σ =
      ⨆ r : {r // Diagonalizes ρ r}, ⨆ s : {s // Diagonalizes σ s},
        let F := canonicalFrame r
        let G := canonicalFrame s
        ⨆ S : Finset (F.index × G.index), ⨆ n : ℕ,
          finiteRegularizedIntegral S (fun k => F.weight k.1) (fun k => G.weight k.2)
            (fun k => overlap F G k.1 k.2) n := by
  unfold relative
  congr 1
  funext r
  congr 1
  funext s
  let F := canonicalFrame r
  let G := canonicalFrame s
  change diagonalRelative r.val s.val = ⨆ S : Finset (F.index × G.index), ⨆ n : ℕ,
    finiteRegularizedIntegral S (fun k => F.weight k.1) (fun k => G.weight k.2)
      (fun k => overlap F G k.1 k.2) n
  exact (diagonalRelative_complete F G).trans
    (spectral_series_finite_regularized (fun k : F.index × G.index => F.weight k.1)
      (fun k => G.weight k.2) (fun k => overlap F G k.1 k.2)
      (fun k => F.weight_nonneg k.1) (fun k => G.weight_nonneg k.2))


end QG.Scalar.Laboratory.RelativeVariational
