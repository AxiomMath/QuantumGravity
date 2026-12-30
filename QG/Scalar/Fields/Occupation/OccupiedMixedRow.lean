import QG.Scalar.Fields.Occupation.OccupiedMixedCoefficient
import QG.Scalar.Fields.Occupation.OccupiedMixedColumns

/-! The mixed Wick row on its original momentum plane and its whole adjoint. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

private def cubicMixedMajorant (c : Constants) (cut : ShearCut) (q : Space3) : ℝ :=
  (cubicLabMixed_majorant c).choose * shellMajorant cut.first q

private theorem cubicMixedMajorant_memLp (c : Constants) (cut : ShearCut) :
    MemLp (cubicMixedMajorant c cut) 2 volume :=
  (shellMajorant_mem cut.first).const_mul _

private theorem cubicMixedPlane_measurable : Measurable cubicMixedPlane := by
  refine measurable_pi_iff.mpr fun l => ?_
  fin_cases l
  · exact measurable_fst
  · exact measurable_snd
  · exact measurable_fst.add measurable_snd

private def cubicMixedKernel (c : Constants) (cut : ShearCut) (j m : ℕ) (a : Spins 3)
    (p : SplitPlane × Modes m) : ℂ :=
  cubicLabMixed c cut j (cubicMixedPlane p.1) a

private theorem cubicMixedKernel_measurable (c : Constants) (cut : ShearCut) (j m : ℕ)
    (a : Spins 3) : Measurable (cubicMixedKernel c cut j m a) :=
  (cubicLabMixed_measurable c cut j a).comp (cubicMixedPlane_measurable.comp measurable_fst)

private theorem cubicMixedKernel_le (c : Constants) (cut : ShearCut) (j m : ℕ) (a : Spins 3)
    (p : SplitPlane × Modes m) : ‖cubicMixedKernel c cut j m a p‖ ≤
      ‖cubicMixedMajorant c cut p.1.1‖ :=
  ((cubicLabMixed_majorant c).choose_spec.2 cut j (cubicMixedPlane p.1) a).trans (le_abs_self _)

private def cubicMixedSplitter (c : Constants) (cut : ShearCut) (j m : ℕ) (a : Spins 3) :
    Lp ℂ 2 (incidentMeasure (dm m)) →L[ℂ] Lp ℂ 2 (splitMeasure (dm m)) :=
  rareReturn_splitBlock (dm m) (cubicMixedKernel_measurable c cut j m a)
    (cubicMixedMajorant_memLp c cut) (cubicMixedKernel_le c cut j m a)

/-- Relative-fibre operator bound before the two Fock ladder factors. -/
def cubicMixedFibreBound (c : Constants) (cut : ShearCut) : ℝ :=
  Real.sqrt (∫ q, ‖cubicMixedMajorant c cut q‖ ^ 2)

/-- A bound common to all initial cuts and retained shells. -/
def cubicMixedUniformFibreBound (c : Constants) : ℝ :=
  Real.sqrt (∫ q, ‖(cubicLabMixed_majorant c).choose * shellMajorant 0 q‖ ^ 2)

theorem cubicMixedFibreBound_le_uniform (c : Constants) (cut : ShearCut) :
    cubicMixedFibreBound c cut ≤ cubicMixedUniformFibreBound c := by
  have hB := (cubicLabMixed_majorant c).choose_spec.1.le
  have hM : MemLp (fun q => (cubicLabMixed_majorant c).choose * shellMajorant 0 q) 2 volume :=
    (shellMajorant_mem 0).const_mul _
  have hr : 2 / (2 : ℝ) ^ cut.first ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ cut.first)]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := cut.first)]
  apply Real.sqrt_le_sqrt
  refine integral_mono ((cubicMixedMajorant_memLp c cut).integrable_norm_pow (by decide))
    (hM.integrable_norm_pow (by decide)) fun q => ?_
  have hq : shellMajorant cut.first q ≤ shellMajorant 0 q := by
    by_cases hq : ‖q‖ ≤ 2 / (2 : ℝ) ^ cut.first
    · have hq₀ : ‖q‖ ≤ 2 / (2 : ℝ) ^ 0 := by simpa using hq.trans hr
      rw [shellMajorant, shellMajorant, ite_eq_left hq, ite_eq_left hq₀]
    · rw [shellMajorant, ite_eq_right hq]
      exact shellMajorant_nonneg 0 q
  rw [cubicMixedMajorant, Real.norm_of_nonneg (mul_nonneg hB (shellMajorant_nonneg _ _)),
    Real.norm_of_nonneg (mul_nonneg hB (shellMajorant_nonneg _ _))]
  exact pow_le_pow_left₀ (mul_nonneg hB (shellMajorant_nonneg _ _))
    (mul_le_mul_of_nonneg_left hq hB) 2

private theorem cubicMixedSplitter_norm (c : Constants) (cut : ShearCut) (j m : ℕ)
    (a : Spins 3) : ‖cubicMixedSplitter c cut j m a‖ ≤ cubicMixedFibreBound c cut :=
  rareReturn_splitBlock_norm (dm m) (cubicMixedKernel_measurable c cut j m a)
    (cubicMixedMajorant_memLp c cut) (cubicMixedKernel_le c cut j m a)

variable {H : Hilbert} {h : ℝ} (F : Fock H h) (c : Constants) (cut : ShearCut) (j : ℕ)

/-- One upward ordered spin entry, with exactly `m` unchanged spectators. -/
def cubicMixedSpinBlock (m : ℕ) (a : Spins 3) : Op H :=
  (cubicMixedOutColumn F m ![a 0, a 1]).adjoint.comp
    ((cubicMixedSplitter c cut j m a).comp (cubicMixedInColumn F m (a 2)))

private def cubicMixedMatrixDensity (m : ℕ) (a : Spins 3) (u v : H.E)
    (p : SplitPlane × Modes m) : ℂ :=
  conj (raw (F.wave (2 + m) u) (![p.1.1, p.1.2], ![a 0, a 1]) p.2) *
    cubicLabMixed c cut j (cubicMixedPlane p.1) a *
      raw (F.wave (1 + m) v) (fun _ => p.1.1 + p.1.2, fun _ => a 2) p.2

private theorem cubicMixedMatrixDensity_ae (m : ℕ) (a : Spins 3) (u v : H.E) :
    (fun p => ⟪cubicMixedOutColumn F m ![a 0, a 1] u p,
      cubicMixedSplitter c cut j m a (cubicMixedInColumn F m (a 2) v) p⟫_ℂ) =ᵐ[splitMeasure (dm m)]
      cubicMixedMatrixDensity F c cut j m a u v := by
  let V := cubicMixedInColumn F m (a 2) v
  have hS := rareReturn_splitBlock_ae (dm m) (cubicMixedKernel_measurable c cut j m a)
    (cubicMixedMajorant_memLp c cut) (cubicMixedKernel_le c cut j m a) V
  have hV := (splitIncident_quasiPreserving (dm m)).ae_eq_comp (cubicMixedInColumn_ae F m (a 2) v)
  filter_upwards [hS, hV, cubicMixedOutColumn_ae F m ![a 0, a 1] u] with p hs hv hu
  change cubicMixedSplitter c cut j m a V p =
    cubicMixedKernel c cut j m a p * V (p.1.1 + p.1.2, p.2) at hs
  change V (p.1.1 + p.1.2, p.2) =
    raw (F.wave (1 + m) v) (fun _ => p.1.1 + p.1.2, fun _ => a 2) p.2 at hv
  change ⟪cubicMixedOutColumn F m ![a 0, a 1] u p, cubicMixedSplitter c cut j m a V p⟫_ℂ = _
  simp only [RCLike.inner_apply', hu, hs, hv, cubicMixedKernel, cubicMixedMatrixDensity, mul_assoc]

theorem cubicMixedSpinBlock_integrable (m : ℕ) (a : Spins 3) (u v : H.E) :
    Integrable (cubicMixedMatrixDensity F c cut j m a u v) (splitMeasure (dm m)) :=
  (L2.integrable_inner (𝕜 := ℂ) _ _).congr (cubicMixedMatrixDensity_ae F c cut j m a u v)

/-- The actual Fock columns read the two normalized removals on the exact
conservation plane. The spectator measure includes all spectator spins. -/
theorem cubicMixedSpinBlock_inner (m : ℕ) (a : Spins 3) (u v : H.E) :
    ⟪u, cubicMixedSpinBlock F c cut j m a v⟫_ℂ =
      ∫ p : SplitPlane × Modes m,
        conj (raw (F.wave (2 + m) u) (![p.1.1, p.1.2], ![a 0, a 1]) p.2) *
          cubicLabMixed c cut j (cubicMixedPlane p.1) a *
            raw (F.wave (1 + m) v) (fun _ => p.1.1 + p.1.2, fun _ => a 2) p.2
        ∂splitMeasure (dm m) := by
  rw [cubicMixedSpinBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae (cubicMixedMatrixDensity_ae F c cut j m a u v)

theorem cubicMixedSpinBlock_norm (m : ℕ) (a : Spins 3) :
    ‖cubicMixedSpinBlock F c cut j m a‖ ≤
      mixedRemovalFactor 2 m * (cubicMixedFibreBound c cut * mixedRemovalFactor 1 m) := by
  unfold cubicMixedSpinBlock
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
  apply mul_le_mul (cubicMixedOutColumn_norm F m _) _ (norm_nonneg _) (Real.sqrt_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (cubicMixedSplitter_norm c cut j m a) (cubicMixedInColumn_norm F m _)
      (norm_nonneg _) (Real.sqrt_nonneg _))

theorem cubicMixedRaise_mem_range (N m : ℕ) : m ∈ Finset.range (N - 1) ↔ m + 2 ≤ N := by
  rw [Finset.mem_range]
  omega

/-- Exactly the upward transitions with both sectors at most `N`. -/
def cubicMixedRaise (N : ℕ) : Op H :=
  ∑ m ∈ Finset.range (N - 1), ∑ a : Spins 3, cubicMixedSpinBlock F c cut j m a

/-- Sum on the physical shell and take the adjoint of the whole upward row. -/
def canonicalCubicMixedRow (N : ℕ) : Op H :=
  let T := cubicMixedRaise F c cut j N
  T + T.adjoint

theorem cubicMixedRaise_inner (N : ℕ) (u v : H.E) :
    ⟪u, cubicMixedRaise F c cut j N v⟫_ℂ =
      ∑ m ∈ Finset.range (N - 1), ∑ a : Spins 3,
        ∫ p, cubicMixedMatrixDensity F c cut j m a u v p ∂splitMeasure (dm m) := by
  simp only [cubicMixedRaise, _root_.sum_apply, inner_sum, cubicMixedSpinBlock_inner,
    cubicMixedMatrixDensity]

theorem canonicalCubicMixedRow_inner (N : ℕ) (u v : H.E) :
    ⟪u, canonicalCubicMixedRow F c cut j N v⟫_ℂ =
      (∑ m ∈ Finset.range (N - 1), ∑ a : Spins 3,
        ∫ p, cubicMixedMatrixDensity F c cut j m a u v p ∂splitMeasure (dm m)) +
      conj (∑ m ∈ Finset.range (N - 1), ∑ a : Spins 3,
        ∫ p, cubicMixedMatrixDensity F c cut j m a v u p ∂splitMeasure (dm m)) := by
  rw [canonicalCubicMixedRow, add_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (cubicMixedRaise F c cut j N u) v,
    cubicMixedRaise_inner, cubicMixedRaise_inner]

theorem canonicalCubicMixedRow_selfAdjoint (N : ℕ) : IsSelfAdjoint (canonicalCubicMixedRow F c cut j N) := by
  let T := cubicMixedRaise F c cut j N
  change star (T + star T) = T + star T
  rw [star_add, star_star, add_comm]

/-- The estimate is uniform in the absolute shell and has no spectator
volume or cardinality factor. The two removal factors retain the occupation cost. -/
theorem canonicalCubicMixedRow_norm (N : ℕ) :
    ‖canonicalCubicMixedRow F c cut j N‖ ≤
      2 * ∑ m ∈ Finset.range (N - 1), ∑ _a : Spins 3,
        mixedRemovalFactor 2 m * (cubicMixedFibreBound c cut * mixedRemovalFactor 1 m) := by
  have hb : ‖cubicMixedRaise F c cut j N‖ ≤
      ∑ m ∈ Finset.range (N - 1), ∑ _a : Spins 3,
        mixedRemovalFactor 2 m * (cubicMixedFibreBound c cut * mixedRemovalFactor 1 m) := by
    unfold cubicMixedRaise
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => cubicMixedSpinBlock_norm F c cut j m a))
  unfold canonicalCubicMixedRow
  dsimp only
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, ← two_mul]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem canonicalCubicMixedRow_norm_uniform (N : ℕ) :
    ‖canonicalCubicMixedRow F c cut j N‖ ≤
      2 * ∑ m ∈ Finset.range (N - 1), ∑ _a : Spins 3,
        mixedRemovalFactor 2 m * (cubicMixedUniformFibreBound c * mixedRemovalFactor 1 m) := by
  refine (canonicalCubicMixedRow_norm F c cut j N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun _ _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cubicMixedFibreBound_le_uniform c cut) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

theorem CubicShellInput.canonicalMixedRow_selfAdjoint (S : CubicShellInput) (D : CubicDefectBump)
    (N : ℕ) : IsSelfAdjoint (S.row F N j D (canonicalCubicMixedRow F c cut j N)) :=
  S.row_selfAdjoint F N j D (canonicalCubicMixedRow_selfAdjoint F c cut j N)

end QG.Scalar.Fields.OccupiedSandwich
