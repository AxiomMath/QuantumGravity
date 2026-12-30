import QG.Canonical.CellRegion

/-! A finite dyad list for a closed interval of reference energies. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open QG.Canonical.CellRegion (scale)

set_option autoImplicit false

/-- The dyads near at least one energy in the prescribed interval. -/
def NewtonDyadList (u lo hi L : ℝ) (I : Finset ℕ) : Prop :=
  ∀ i, i ∈ I ↔ ∃ e ∈ Icc lo hi, L*e/4 ≤ u*scale i ∧ u*scale i ≤ 4*(L*e)

/-- The upper endpoint bounds every near dyad by a finite initial segment. -/
theorem newton_dyad_list_exists {u lo hi L : ℝ} (hu : 0 < u) (hL : 0 < L) :
    ∃ I : Finset ℕ, NewtonDyadList u lo hi L I := by
  classical
  have hTop : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hTop.eventually_gt_atTop (4*(L*hi)/u))
  refine ⟨(Finset.range n).filter
    (fun i => ∃ e ∈ Icc lo hi, L*e/4 ≤ u*scale i ∧ u*scale i ≤ 4*(L*e)), ?_⟩
  intro i
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_range.mpr ?_, h⟩⟩
  obtain ⟨e, he, _, hie⟩ := h
  have hScale : scale i ≤ 4*(L*hi)/u := by
    rw [le_div_iff₀ hu, mul_comm (scale i)]
    exact hie.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he.2 hL.le) (by norm_num))
  exact lt_of_not_ge fun hi => (hn i hi).not_ge hScale

/-- On the common list, every dilation lies between one and the price
set by the lower endpoint. -/
theorem newton_dyad_list_scale {u lo hi L : ℝ} (hu : 0 < u) (hL : 0 < L)
    (hlo : 0 < lo) (hhi : 4*hi ≤ u) {I : Finset ℕ} (hI : NewtonDyadList u lo hi L I) :
    ∀ i ∈ I, 1 ≤ L/scale i ∧ L/scale i ≤ 4*u/lo := by
  intro i hi
  obtain ⟨e, he, hLow, hUp⟩ := (hI i).mp hi
  have hs : 0 < scale i := by unfold scale; positivity
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hs, one_mul]
    apply le_of_mul_le_mul_left _ hu
    calc
      u * scale i ≤ 4*(L*e) := hUp
      _ = L * (4*e) := by ring
      _ ≤ L * u := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left he.2 (by norm_num)).trans hhi) hL.le
      _ = u * L := mul_comm _ _
  · rw [div_le_iff₀ hs, div_mul_eq_mul_div, le_div_iff₀ hlo]
    have hLower := mul_le_mul_of_nonneg_left he.1 hL.le
    linarith only [hLow, hLower]

/-- Every index in the common list satisfies any prescribed eventual
condition once the physical scale is sufficiently large. -/
theorem newton_dyad_list_tail {u lo hi : ℝ} (hu : 0 < u) (hlo : 0 < lo)
    {Q : ℕ → Prop} (hQ : ∀ᶠ i in atTop, Q i) :
    ∀ᶠ L : ℝ in atTop, ∀ I : Finset ℕ, NewtonDyadList u lo hi L I →
      ∀ i ∈ I, Q i := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp hQ
  filter_upwards [eventually_ge_atTop (4*u*scale n/lo), eventually_gt_atTop (0:ℝ)]
    with L hL hPos
  intro I hI i hi
  obtain ⟨e, he, hLow, _⟩ := (hI i).mp hi
  have hLarge : 4*u*scale n ≤ L*e :=
    ((div_le_iff₀ hlo).mp hL).trans (mul_le_mul_of_nonneg_left he.1 hPos.le)
  apply hn i
  by_contra! h
  have hScale : u*scale i < u*scale n :=
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h) hu
  linarith only [hLow, hLarge, hScale]

end QG.Scalar.Laboratory
