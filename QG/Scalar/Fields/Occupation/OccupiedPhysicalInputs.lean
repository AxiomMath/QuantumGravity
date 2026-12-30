import QG.Scalar.Fields.Occupation.OccupiedNearby
import QG.Scalar.Fields.Occupation.OccupiedCompression

/-! Physical nearby masks, dyadic anchor classes and corrected slow
tails in the occupied readback constructors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open OuterLowCountInstalled
open QG.Canonical.CellRegion
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private slowBand_measurable slowBand_perm from QG.Scalar.Fields.Occupation.OccupiedSlowSandwich

variable {c : Constants} {x : Realized c}

def anchorDyad (i : Fin 3) (j : ℕ) : ℝ := (2 : ℝ) ^ (3*j + i.val)

/-- Body-unit window in the actual laboratory spectral resolution. -/
def anchorWindow (c : Constants) (i : Fin 3) (j : ℕ) : Set ℝ :=
  Ioo ((45/100 : ℝ) * (c.mass * anchorDyad i j)) ((22/10 : ℝ) * (c.mass * anchorDyad i j))

private theorem anchorWindow_disjoint (c : Constants) (i : Fin 3) :
    Pairwise fun j k => Disjoint (anchorWindow c i j) (anchorWindow c i k) := by
  have hlt (j k : ℕ) (hjk : j < k) : Disjoint (anchorWindow c i j) (anchorWindow c i k) := by
    have hr : 8 * anchorDyad i j ≤ anchorDyad i k := by
      unfold anchorDyad
      rw [show (8 : ℝ) = 2^3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hm := reached_prefix_mass_pos (c := c)
    have hpos : 0 ≤ c.mass * anchorDyad i j := mul_nonneg hm.le (by unfold anchorDyad; positivity)
    have hsep : (22/10 : ℝ) * (c.mass * anchorDyad i j) ≤ (45/100 : ℝ) * (c.mass * anchorDyad i k) := by
      have h := mul_le_mul_of_nonneg_left hr hm.le
      nlinarith
    exact Set.disjoint_left.mpr fun e h₁ h₂ => h₂.1.not_ge (h₁.2.le.trans hsep)
  intro j k h
  rcases lt_or_gt_of_ne h with h' | h'
  · exact hlt j k h'
  · exact (hlt k j h').symm

/-- The original finite window of anchored shell indices. Here `2^k`
is the shell radius. -/
def anchorShellIndices (b : ℝ) : Finset ℕ :=
  (Finset.range (⌈b * Real.log b⌉₊ + 1)).filter fun k =>
    (2 : ℝ) ^ k ∈ Icc (b / Real.log b) (b * Real.log b)

theorem mem_anchorShellIndices (b : ℝ) (k : ℕ) : k ∈ anchorShellIndices b ↔
    (2 : ℝ) ^ k ∈ Icc (b / Real.log b) (b * Real.log b) := by
  simp only [anchorShellIndices, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hk
  have hkPow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_pow_self (n := k) (by decide : 1 < (2 : ℕ))).le
  have hkCap : (k : ℝ) ≤ (⌈b * Real.log b⌉₊ : ℝ) :=
    hkPow.trans (hk.2.trans (Nat.le_ceil _))
  exact Nat.lt_succ_of_le (by exact_mod_cast hkCap)

private def anchorShellSum (b : ℝ) (K : ℕ → Op x.H) : Op x.H :=
  ∑ k ∈ anchorShellIndices b, K k

private theorem anchorShellSum_selfAdjoint (b : ℝ) (K : ℕ → Op x.H)
    (hK : ∀ j, IsSelfAdjoint (K j)) : IsSelfAdjoint (anchorShellSum b K) := by
  unfold IsSelfAdjoint anchorShellSum
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => (hK j).star_eq

/-- The anchor nearby mask through the maximal count on the original
carrier and widened energy window. -/
def anchorNearby16 (x : Realized c) (g : Bump) (D : Fin 3 → ℕ → ℝ)
    (i : Fin 3) (j : ℕ) : Op x.H :=
  nearby16 x g ⌈((22/10 : ℝ) * anchorDyad i j) ^ 3⌉₊ (D i j)

/-- Assemble the physical anchor windows from their actual anchored
shell operators, bounded on the prescribed local count, and the common
even averaging weight. The clipped amplitude uses the body-unit scale. -/
theorem exists_anchorOnNearby16 (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (g : Bump) (D : Fin 3 → ℕ → ℝ) (χ π : Fin 3 → ℕ → ℝ → ℂ)
    (hχ : ∀ i j, IsBoundedBorel (χ i j)) (hπ : ∀ i j, IsBoundedBorel (π i j))
    (hχr : ∀ i j z, star (χ i j z) = χ i j z)
    (hπr : ∀ i j z, star (π i j z) = π i j z)
    (K : Fin 3 → ℕ → ℕ → Op x.H) (hK : ∀ i j k, IsSelfAdjoint (K i j k))
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hψr : ∀ t, star (ψ t) = ψ t) :
    ∃ A : InstalledAnchor (x := x) W start, A.window = anchorWindow c ∧ A.scale = anchorDyad ∧
      A.delta = (fun i j => c.mass * anchorDyad i j ^ (-(1/2 : ℝ))) ∧
      A.chi = χ ∧ A.pi = π ∧ A.near = anchorNearby16 x g D ∧
      A.shells = (fun i j => anchorShellSum (anchorDyad i j) (K i j)) ∧ A.weight = ψ :=
  exists_installedAnchor W start (anchorWindow c) (fun _ _ => measurableSet_Ioo)
    (anchorWindow_disjoint c) anchorDyad (fun i j => c.mass * anchorDyad i j ^ (-(1/2 : ℝ)))
    χ π hχ hπ hχr hπr (anchorNearby16 x g D) (fun i j => anchorShellSum (anchorDyad i j) (K i j))
    (fun _ _ => nearby16_selfAdjoint _ _ _ _) (fun i j => anchorShellSum_selfAdjoint _ _ (hK i j)) hψ hψr

/-- The slow nearby mask uses the whole list through the exact count cap
of the maximum block. -/
def slowNearby16 (x : Realized c) (g : Bump) (R D : ℕ → ℝ) (j : ℕ) : Op x.H :=
  nearby16 x g ⌈R j ^ (2+1/32 : ℝ)⌉₊ (D j)

theorem slowBandProjection_finiteCount (W : Canonical.RadialDelay.Windows) (start R : ℝ)
    (v : x.H.E) : finiteCount x ⌈R ^ (2+1/32 : ℝ)⌉₊ (slowBandProjection W start R v) := by
  apply (finiteCount_iff _ _).2
  intro n hn
  let S := slowBand (c := c) W start R
  filter_upwards [shellSetProjection_wave x S (slowBand_measurable W start R)
    (slowBand_perm W start R) n v] with k hk
  change x.F.wave n (shellSetProjection x S (slowBand_measurable W start R)
    (slowBand_perm W start R) v) k = 0
  rw [hk]
  apply ite_eq_right
  intro hm
  have h := hm.2.2.2.1
  have hN : (⌈R ^ (2+1/32 : ℝ)⌉₊ : ℝ) < n := by exact_mod_cast hn
  exact ((Nat.le_ceil _).trans_lt hN).not_ge h

theorem correctedShellTail_hasSum (R : ℝ) (r : ℕ → ℝ) (K : ℕ → Op x.H)
    (hK : Summable fun k => ‖K k‖) :
    HasSum (fun k => if R * Real.exp (Real.log R ^ (3/4 : ℝ)) ≤ r k then K k else 0)
      (correctedShellTail R r K) := by
  apply Summable.hasSum
  apply Summable.of_norm
  apply hK.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
  split
  · exact le_rfl
  · exact norm_zero.le.trans (norm_nonneg _)

/-- Both original slow action readbacks follow from the same physical
nearby rows and the bounded realization of each corrected tail. -/
theorem exists_slowOnNearby16 (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (g : Bump) (R D : ℕ → ℝ) (hR : Tendsto R atTop atTop) (b : ℝ) (hb : 0 < b)
    (r : ℕ → ℝ) (K : ℕ → ℕ → Op x.H) (hK : ∀ j k, IsSelfAdjoint (K j k))
    (hTail : ∀ j, Summable fun k => ‖K j k‖) :
    ∃ S : InstalledSlow (x := x) W start, S.R = R ∧ S.near = slowNearby16 x g R D ∧
      S.shells = (fun j => correctedShellTail (R j) r (K j)) ∧ S.b = b ∧
      ∀ j, HasSum (fun k => if R j * Real.exp (Real.log (R j) ^ (3/4 : ℝ)) ≤ r k
        then K j k else 0) (S.shells j) := by
  let near := slowNearby16 x g R D
  let shell := fun j => correctedShellTail (R j) r (K j)
  obtain ⟨hI, _, _, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  have hSlab (j : ℕ) : Summable (slowCompressionTerm W start R near shell (rareReturn_outerDyadicSlab b j)) := by
    cases j with
    | zero =>
      exact slowCompression_summable W start R hR near shell (hI 0)
        (D := b) (fun _ h => (show _ < b from h).le)
    | succ j =>
      exact slowCompression_summable W start R hR near shell (hI (j+1))
        (D := rareReturn_outerDyadicBoundary b (j+1)) (fun _ h => h.2.le)
  have hBoundary (j : ℕ) : Summable (slowCompressionTerm W start R near shell
      (rareReturn_outerDyadicBoundaryWindow b j)) := by
    exact slowCompression_summable W start R hR near shell (hJ j)
      (D := 6 * rareReturn_outerDyadicBoundary b j / 5) (fun _ h => h.2)
  obtain ⟨S, hSR, hSN, hSK, hSb⟩ := exists_installedSlow W start R near shell b hb
    (fun _ => nearby16_selfAdjoint _ _ _ _) (fun j => correctedShellTail_selfAdjoint _ _ _ (hK j))
    hSlab hBoundary
  refine ⟨S, hSR, hSN, hSK, hSb, fun j => ?_⟩
  rw [hSK]
  exact correctedShellTail_hasSum (R j) r (K j) (hTail j)

end QG.Scalar.Fields.OccupiedSandwich
