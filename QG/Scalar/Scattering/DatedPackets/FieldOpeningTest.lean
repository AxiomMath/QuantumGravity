import QG.Scalar.Scattering.LateTime.Waves.FieldKernelSector
import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.DatedPackets.FieldJoin

/-! Dispersion of the opened count-two vertex. Both configuration
tests may depend on the date. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin

variable {H : Hilbert} (S : Sectors H)

private theorem sectorInner_swap {n : ℕ} (a b : Sector n) :
    conj (sectorInner a b) = sectorInner b a := by
  rw [sectorInner, sectorInner, ← integral_conj]
  simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]

private theorem one_axis (u : realFrameSpace) :
    S.wave 1 (orderedPower S 1 u) =ᵐ[volume] oneBody (configuration u) := by
  refine ((orderedCount_wave_same S 1 _).trans (S.exponential (config_valid u) 1)).trans ?_
  refine .of_forall fun k => funext fun i => ?_
  simp [exponentialSector, oneBody]

private theorem two_axes (u v : realFrameSpace) :
    addSlot (S.wave 1 (orderedPower S 1 u)) (S.wave 1 (orderedPower S 1 v)) =ᵐ[volume]
      addSlot (oneBody (configuration u)) (oneBody (configuration v)) := by
  have he := (fieldJoinAppend_preserving 1 1).symm (fieldJoinAppend 1 1)
  filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae (one_axis S u),
    (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae (one_axis S v)]
    with k h₁ h₂
  change S.wave 1 (orderedPower S 1 u) (k ∘ Fin.castAdd 1) = oneBody (configuration u) (k ∘ Fin.castAdd 1) at h₁
  change S.wave 1 (orderedPower S 1 v) (k ∘ Fin.natAdd 1) = oneBody (configuration v) (k ∘ Fin.natAdd 1) at h₂
  funext i
  simp only [addSlot, ← Function.comp_def, h₁, h₂]

theorem fieldOpening_pair (u v : realFrameSpace) (w : H.E) :
    ⟪orderedPure (orderedPower S 1 u) (orderedPower S 1 v), orderedSplit S 1 1 w⟫_ℂ =
      (Real.sqrt 2 : ℂ) * sectorInner (addSlot (oneBody (configuration u))
        (oneBody (configuration v))) (S.wave 2 w) := by
  let a := orderedPower S 1 u
  let b := orderedPower S 1 v
  let z := (orderedSplit S 1 1).adjoint (orderedPure a b)
  have hzero (k : ℕ) (hk : k ≠ 1+1) : S.wave k z =ᵐ[volume] 0 := by
    have h := orderedCount_wave_other S hk z
    rwa [show orderedCount S (1+1) z = z from orderedSplit_adjoint_count S 1 1 _] at h
  have hslot := ordered_addSlot (f := S.wave 1 a) (g := S.wave 1 b)
    ⟨(S.valid 1 a).1,(S.valid 1 a).2.2⟩ ⟨(S.valid 1 b).1,(S.valid 1 b).2.2⟩
  rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm,
    Fields.sector_only_pairing S hzero,
    sectorInner_congr EventuallyEq.rfl (orderedSplit_adjoint_wave S 1 1 a b),
    ← Complex.coe_smul, sector_smul_right, map_mul, Complex.conj_ofReal,
    sectorInner_symmetrize_right (S.valid _ w) hslot.1, sectorInner_swap,
    sectorInner_congr (two_axes S u v) EventuallyEq.rfl]
  norm_num [Nat.choose]

variable {c : Constants} {x : Realized c}

theorem fieldOpening_test (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (w : x.H.E) (out : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in times out, ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖⟪orderedPure (orderedPower S 1 u) (orderedPower S 1 v),
        orderedSplit S 1 1 (fieldFlight x t w)⟫_ℂ‖ ≤ ε := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  filter_upwards [fieldKernel_sector c out (S.valid 2 w).1 (ε / Real.sqrt 2)
    (div_pos hε h2)] with t ht u v hu hv
  have hw := fieldFlight_wave x 2 w t
  rw [hF] at hw
  change S.wave 2 (fieldFlight x t w) =ᵐ[volume] fun k =>
    forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave 2 w k at hw
  rw [fieldOpening_pair, sectorInner_congr EventuallyEq.rfl hw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h2.le, mul_comm]
  exact (le_div_iff₀ h2).mp (ht u v hu hv)

end QG.Scalar.Scattering
