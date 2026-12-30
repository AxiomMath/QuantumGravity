import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularWindows
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourSeparation
import QG.Scalar.Scattering.Radial.OccupationPacketNorm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Vacuum windows for the remaining square blocks of one physical colour. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- The radial version of the union of same-colour blocks starting at block
index `M`. The shift `d` is in the exponent of the dyadic scale. -/
def wickVertexDyadic_colourTailRadii (d : ℕ) (J : ℕ → ℝ) (colour M : ℕ) : Set ℝ :=
  ⋃ n : ℕ, if M ≤ Nat.sqrt (d+n) ∧ Nat.sqrt (d+n) % 2 = colour then
    Icc (1 / (24*(2 : ℝ)^(d+n)*wickVertexDyadicStageLength (J n))) (6/(2 : ℝ)^(d+n))
  else ∅

theorem wickVertexDyadic_colourTailRadii_measurable (d : ℕ) (J : ℕ → ℝ) (colour M : ℕ) :
    MeasurableSet (wickVertexDyadic_colourTailRadii d J colour M) := by
  refine MeasurableSet.iUnion fun n => ?_
  split <;> simp

private theorem wickVertexDyadic_colourTailRadii_anti (d : ℕ) (J : ℕ → ℝ) (colour : ℕ) :
    Antitone (wickVertexDyadic_colourTailRadii d J colour) := by
  intro M M' hMM' r hr
  obtain ⟨n, hn⟩ := mem_iUnion.mp hr
  refine mem_iUnion.mpr ⟨n, ?_⟩
  split at hn
  · rename_i h
    rwa [ite_eq_left ⟨hMM'.trans h.1, h.2⟩]
  · exact hn.elim

private theorem wickVertexDyadic_colourTailRadii_upper {d : ℕ} {J : ℕ → ℝ} {colour M : ℕ}
    {r : ℝ} (hr : r ∈ wickVertexDyadic_colourTailRadii d J colour M) :
    r ≤ 6 / (2 : ℝ)^M := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hr
  split at hn
  · rename_i h
    exact hn.2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (h.1.trans (Nat.sqrt_le_self _))))
  · exact hn.elim

/-- The Fock projection onto states with no legs in the later blocks of this colour. -/
def wickVertexDyadic_colourTailVacuum {H : Hilbert} (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (colour M : ℕ) : Op H :=
  let B := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J colour M}
  let hB := (wickVertexDyadic_colourTailRadii_measurable d J colour M).preimage
    continuous_norm.measurable
  ((relativeEntry_countBandNumber B hB).spectral S).P (Iio 1)

theorem wickVertexDyadic_colourTailVacuum_absorb {H : Hilbert} (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (colour : ℕ) {M M' : ℕ} (h : M ≤ M') :
    let P := wickVertexDyadic_colourTailVacuum S d J colour
    (P M').comp (P M) = P M ∧ (P M).comp (P M') = P M :=
  wickVertexDyadic_annularVacuum_absorb S _ _
    (fun _ hMem => wickVertexDyadic_colourTailRadii_anti d J colour h hMem)

private theorem wickVertexDyadic_colourTailVacuum_commonKernel {H : Hilbert} (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (colour : ℕ) (v : H.E)
    (hv : ∀ M, wickVertexDyadic_colourTailVacuum S d J colour M v = 0) :
    v = 0 := by
  apply S.ext
  intro n
  let B (M : ℕ) := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J colour M}
  let hB (M : ℕ) : MeasurableSet (B M) := (wickVertexDyadic_colourTailRadii_measurable d J colour M).preimage
    continuous_norm.measurable
  let A (M : ℕ) := relativeEntry_countBandNumber (B M) (hB M)
  have hEvent : ∀ᵐ k ∂volume, ∀ M,
      S.wave n (0 : H.E) k = if (A M).value n k ∈ Iio (1 : ℝ) then S.wave n v k else 0 := by
    rw [ae_all_iff]
    intro M
    have h := (A M).spectral_event S (Iio (1 : ℝ)) measurableSet_Iio n v
    change ∀ᵐ k ∂volume, S.wave n (wickVertexDyadic_colourTailVacuum S d J colour M v) k =
      if (A M).value n k ∈ Iio (1 : ℝ) then S.wave n v k else 0 at h
    rwa [hv M] at h
  have hRadius : Tendsto (fun M : ℕ => 6 / (2 : ℝ)^M) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)).const_mul (6 : ℝ)
  filter_upwards [hEvent, QG.Scalar.Scattering.ae_shell_leg_ne_zero n] with k hk hLeg
  have hFinite : (Set.univ : Set (Fin n)).Finite := Set.finite_univ
  have hEventually := hFinite.eventually_all.mpr
    (fun i _ => hRadius.eventually_lt_const (norm_pos_iff.mpr (hLeg i)))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hEventually
  have hOutside (i : Fin n) : k i ∉ B M := fun hi =>
    (not_lt_of_ge (wickVertexDyadic_colourTailRadii_upper hi)) (hM M le_rfl i (mem_univ _))
  have hZero : (A M).value n k = 0 := by
    change (∑ i : Fin n, if k i ∈ B M then (1 : ℝ) else 0) = 0
    simp only [ite_eq_right (hOutside _), Finset.sum_const_zero]
  simpa only [hZero, mem_Iio, zero_lt_one, ite_true] using (hk M).symm

/-- In the completed Fock norm the increasing later-band vacuum windows
converge strongly to the identity. This uses the physical Lebesgue laws of
the momentum lists and holds for every vector and all dyadic stages. -/
theorem wickVertexDyadic_colourTailVacuum_tendsto {H : Hilbert} (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (colour : ℕ) (v : H.E) :
    Tendsto (fun M => wickVertexDyadic_colourTailVacuum S d J colour M v) atTop (𝓝 v) := by
  let P := wickVertexDyadic_colourTailVacuum S d J colour
  let K (M : ℕ) := ((P M) - ContinuousLinearMap.id ℂ H.E : Op H).ker
  let (M : ℕ) : CompleteSpace (K M) := by
    apply completeSpace_coe_iff_isComplete.mpr
    exact ((P M) - ContinuousLinearMap.id ℂ H.E : Op H).isClosed_ker.isComplete
  have hK (M : ℕ) (w : H.E) : w ∈ K M ↔ P M w = w := by
    change P M w - w = 0 ↔ _
    exact sub_eq_zero
  have hSelf (M : ℕ) : (P M).adjoint = P M :=
    ((relativeEntry_countBandNumber _ _).spectral S).symm _ measurableSet_Iio
  have hMono : Monotone K := by
    intro M M' hMM' w hw
    exact (hK M' w).mpr (by
      rw [← (hK M w).mp hw]
      exact DFunLike.congr_fun (wickVertexDyadic_colourTailVacuum_absorb S d J colour hMM').1 w)
  have hProj (M : ℕ) (w : H.E) : P M w = (K M).starProjection w := by
    apply Eq.symm
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact (hK M _).mpr (DFunLike.congr_fun
        (wickVertexDyadic_colourTailVacuum_absorb S d J colour (le_refl M)).1 w)
    · refine ((K M).mem_orthogonal _).mpr fun u hu => ?_
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hSelf, (hK M u).mp hu,
        sub_self]
  have hDense : (⨆ M, K M).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    apply le_antisymm _ bot_le
    intro w hw
    have hOrth (M : ℕ) : w ∈ (K M)ᗮ :=
      Submodule.orthogonal_le (le_iSup K M) hw
    exact (Submodule.mem_bot ℂ).mpr (wickVertexDyadic_colourTailVacuum_commonKernel S d J colour w
      (fun M => (hProj M w).trans ((K M).starProjection_apply_eq_zero_iff.mpr (hOrth M))))
  simpa only [← hProj] using Submodule.starProjection_tendsto_self K hMono v hDense.ge

end QG.Scalar.Fields
