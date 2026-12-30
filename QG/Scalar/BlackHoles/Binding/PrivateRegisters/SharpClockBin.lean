import QG.Canonical.BlackHoles.HighClock
import QG.Spectral.Core

/-! The whole-clock comparison restricted to the graph in a single bin. -/

noncomputable section

open Function MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Recognition

namespace QG.Scalar.Binding.SharpClockBin

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
  (d : QG.Canonical.BH.HighClock x f J)

/-- The literal placement of the entire clock bin in true-energy coordinates. -/
def V (j : ℕ) : Iso (d.H j) x.H :=
  (f.regular.trans f.particle).toLinearIsometry.comp (d.put j)

theorem V_apply (j : ℕ) (u : (d.H j).E) :
    V d j u = (f.regular.trans f.particle) (d.put j u) := rfl

/-- Every active block is spectrally supported in its stated closed band. -/
theorem block_support (j : ℕ) (hj : d.s.floor ≤ j) :
    (d.block j).P (Icc (r j / 3) (3 * r j)) = 1 := by
  obtain ⟨_, _, _, _, _, hs⟩ := d.clock j hj
  exact hs

private def damping (t : ℝ) : ℂ := (Real.exp (-(max 0 t)) : ℂ)

private theorem norm_damping (t : ℝ) : ‖damping t‖ = Real.exp (-(max 0 t)) := by
  rw [damping, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private theorem damping_bb : IsBoundedBorel damping := by
  refine ⟨?_, 1, fun t => ?_⟩
  · unfold damping
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.max continuous_id).neg)).measurable
  · rw [norm_damping]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 t))

private theorem damping_norm_le (j : ℕ) (hj : d.s.floor ≤ j) (u : (d.H j).E) :
    ‖(d.block j).bounded damping u‖ ≤ Real.exp (-(r j / 3)) * ‖u‖ := by
  let B := d.block j
  let I := Icc (r j / 3) (3 * r j)
  have hI : MeasurableSet I := measurableSet_Icc
  have hprod : damping * ind I = I.indicator damping := by
    ext t
    by_cases ht : t ∈ I <;> simp [ind, ht]
  have hd : B.bounded (I.indicator damping) u = B.bounded damping u := by
    rw [← hprod, ← boundedMul B damping_bb (indBB hI), boundedInd B hI]
    change B.bounded damping ((d.block j).P (Icc (r j / 3) (3 * r j)) u) = _
    rw [block_support d j hj, one_apply_eq_self]
  rw [← hd]
  apply (B.bounded (I.indicator damping)).le_of_opNorm_le
  apply boundedNorm B (bbInd hI damping_bb) (Real.exp_nonneg _)
  intro t
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht, norm_damping]
    exact Real.exp_le_exp.mpr (neg_le_neg (ht.1.trans (le_max_right 0 t)))
  · rw [indicator_of_notMem ht, norm_zero]
    exact Real.exp_nonneg _

private theorem single_square_summable (j : ℕ) (u : (d.H j).E) :
    Summable (fun i => ‖(Pi.single j u : ∀ i, (d.H i).E) i‖ ^ 2) := by
  apply (hasSum_single j (f := fun i => ‖(Pi.single j u : ∀ i, (d.H i).E) i‖ ^ 2) ?_).summable
  intro i hi
  simp [Pi.single_eq_of_ne hi]

private theorem single_inBins (j : ℕ) (u : (d.H j).E) :
    inBins f d.put (Pi.single j u) (V d j u) := by
  unfold inBins
  let U : ∀ i, (d.H i).E := Pi.single j u
  have h : HasSum (fun i => V d i (U i)) (V d j (U j)) := by
    apply hasSum_single j
    intro i hi
    dsimp only [U]
    rw [Pi.single_eq_of_ne hi, map_zero]
  simpa only [U, Pi.single_eq_same, V_apply] using h

private theorem single_damped (j : ℕ) (u : (d.H j).E) :
    damped d.block (Pi.single j u) = ‖(d.block j).bounded damping u‖ ^ 2 := by
  unfold damped
  rw [tsum_eq_single j]
  · rw [Pi.single_eq_same]
    rfl
  · intro i hi
    rw [Pi.single_eq_of_ne hi, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- The same positive constant as in the whole-clock bound controls the
true-energy graph residual on each active bin. -/
theorem graph_estimate :
    ∃ K > (0 : ℝ), ∀ j ≥ d.s.floor, ∀ u w : (d.H j).E,
      Graph (d.block j).operator u w →
      ∃ h, Graph x.D.energy.operator (V d j u) h ∧
        ‖(c.mass)⁻¹ • h - V d j w‖ ≤ K * Real.exp (-(r j / 3)) * ‖u‖ := by
  obtain ⟨K, hK, hMoves⟩ := d.moves
  refine ⟨K, hK, fun j hj u w huw => ?_⟩
  have hGraph : blockGraph d.block (Pi.single j u) (Pi.single j w) d.s.floor := by
    refine ⟨single_square_summable d j u, single_square_summable d j w, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ j := ne_of_lt (hi.trans_le hj)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
      exact ⟨rfl, rfl⟩
    · intro i _
      by_cases h : i = j
      · subst i
        simpa only [Pi.single_eq_same] using huw
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
        exact graphMem.mpr (d.block i).operator.graph.zero_mem
  obtain ⟨a, b, h, ha, hb, hg, herr, _⟩ := hMoves _ _ hGraph
  have hea : a = V d j u := ha.unique (single_inBins d j u)
  have heb : b = V d j w := hb.unique (single_inBins d j w)
  rw [hea] at hg
  rw [heb, single_damped d j u] at herr
  refine ⟨h, hg, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  calc
    _ ≤ K ^ 2 * ‖(d.block j).bounded damping u‖ ^ 2 := herr
    _ ≤ K ^ 2 * (Real.exp (-(r j / 3)) * ‖u‖) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (damping_norm_le d j hj u) _) (sq_nonneg K)
    _ = _ := by ring

end QG.Scalar.Binding.SharpClockBin
