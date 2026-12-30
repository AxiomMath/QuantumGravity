import QG.Scalar.Laboratory.Dials.DialCappedBlockTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite radial products covering the original lower spectral cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

/-- The lower edge of one open band on a uniform radial grid. -/
def dialGridLower (δ : ℝ) {m : ℕ} (i : Fin m) : ℝ := (i : ℝ) * δ

/-- The upper edge of one open band on a uniform radial grid. -/
def dialGridUpper (δ : ℝ) {m : ℕ} (i : Fin m) : ℝ := ((i : ℝ) + 1) * δ

theorem dialGrid_width (δ : ℝ) {m : ℕ} (i : Fin m) :
    dialGridUpper δ i - dialGridLower δ i = δ := by
  unfold dialGridUpper dialGridLower
  ring

theorem dialGrid_disjoint {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Pairwise fun i j : Fin m => Disjoint (dialRadialBand (dialGridLower δ i) (dialGridUpper δ i))
      (dialRadialBand (dialGridLower δ j) (dialGridUpper δ j)) := by
  have hLt (i j : Fin m) (hij : i < j) :
      Disjoint (dialRadialBand (dialGridLower δ i) (dialGridUpper δ i))
        (dialRadialBand (dialGridLower δ j) (dialGridUpper δ j)) := by
    apply Set.disjoint_left.mpr
    intro k hi hj
    have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (hj.1.trans (hi.2.trans_le (mul_le_mul_of_nonneg_right h hδ.le))).false
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact hLt i j hij
  · exact (hLt j i hji).symm

private theorem dialGrid_ae_noEdges (δ : ℝ) :
    ∀ᵐ k : Space3 ∂volume, ∀ i : ℕ, ‖k‖ ≠ (i : ℝ) * δ := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  push Not
  change volume {k : Space3 | ‖k‖ = (i : ℝ) * δ} = 0
  rw [show {k : Space3 | ‖k‖ = (i : ℝ) * δ} = Metric.sphere 0 ((i : ℝ) * δ) by
    ext k
    simp only [mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]]
  exact Measure.addHaar_sphere volume 0 _

private theorem dialGrid_cover_point {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (k : Space3)
    (hTop : ‖k‖ < (m : ℝ) * δ) (hEdge : ∀ i : ℕ, ‖k‖ ≠ (i : ℝ) * δ) :
    ∃ i : Fin m, k ∈ dialRadialBand (dialGridLower δ i) (dialGridUpper δ i) := by
  let i := ⌊‖k‖ / δ⌋₊
  have hq : 0 ≤ ‖k‖ / δ := div_nonneg (norm_nonneg _) hδ.le
  have hm : i < m := (Nat.floor_lt hq).mpr ((div_lt_iff₀ hδ).mpr hTop)
  have hL : (i : ℝ) * δ ≤ ‖k‖ := (le_div_iff₀ hδ).mp (Nat.floor_le hq)
  have hU : ‖k‖ < ((i : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (‖k‖ / δ))
  exact ⟨⟨i, hm⟩, lt_of_le_of_ne hL (hEdge i).symm, hU⟩

/-- The labels of all grid products whose summed lower energies meet the original cut. -/
def dialGridBlocks (h d δ : ℝ) (m n : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter fun p => ∑ j, h * dialGridLower δ (p j) ≤ d

theorem dialGridBlocks_low {h d δ : ℝ} {m n : ℕ} {p : Fin n → Fin m}
    (hp : p ∈ dialGridBlocks h d δ m n) : ∑ j, h * dialGridLower δ (p j) ≤ d :=
  (Finset.mem_filter.mp hp).2

/-- The sharp sector cut implies support in a finite union of admissible products.
Only the grid spheres are discarded, under the original Lebesgue law. -/
theorem dialGridBlocks_ae_cover {h d δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (m n : ℕ)
    (hTop : d < h * ((m : ℝ) * δ)) :
    ∀ᵐ k : Shell n ∂volume, (freeTotal h k).1 ≤ d →
      ∃ p ∈ dialGridBlocks h d δ m n,
        ∀ j, k j ∈ dialRadialBand (dialGridLower δ (p j)) (dialGridUpper δ (p j)) := by
  have hEdge : ∀ j : Fin n, ∀ᵐ k : Shell n ∂volume, ∀ i : ℕ, ‖k j‖ ≠ (i : ℝ) * δ :=
    fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae
      (dialGrid_ae_noEdges δ)
  filter_upwards [ae_all_iff.mpr hEdge] with k hk he
  rw [freeTotal_time] at he
  have hj (j : Fin n) : ‖k j‖ < (m : ℝ) * δ := by
    apply (mul_lt_mul_iff_of_pos_left hh).mp
    have hs : h * ‖k j‖ ≤ ∑ i, h * ‖k i‖ :=
      Finset.single_le_sum (fun i _ => mul_nonneg hh.le (norm_nonneg (k i))) (Finset.mem_univ j)
    exact hs.trans_lt (he.trans_lt hTop)
  choose p hp using fun j => dialGrid_cover_point hδ m (k j) (hj j) (hk j)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, hp⟩
  exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j).1.le hh.le).trans he

/-- One finite radial grid works simultaneously for every occupation up to `N`
and any prescribed finite radial reach `R`. -/
theorem exists_dialStrictGrid {h d D : ℝ} (hh : 0 < h) (hGap : d < D) (N : ℕ) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m : ℕ, R < (m : ℝ) * δ ∧ d < h * ((m : ℝ) * δ) ∧
      d + h * N * δ ≤ D := by
  let δ := (D - d) / (h * ((N : ℝ) + 1))
  have hDen : 0 < h * ((N : ℝ) + 1) := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hGap) hDen
  obtain ⟨m, hm⟩ := exists_nat_gt (max R (d / h) / δ)
  have hR := (div_lt_iff₀ hδ).mp hm
  refine ⟨δ, hδ, m, (le_max_left R (d / h)).trans_lt hR, ?_, ?_⟩
  · nlinarith [(div_lt_iff₀ hh).mp ((le_max_right R (d / h)).trans_lt hR)]
  · have h : δ * (h * ((N : ℝ) + 1)) = D - d := div_mul_cancel₀ _ hDen.ne'
    nlinarith [mul_nonneg hh.le hδ.le]

end QG.Scalar.Laboratory
