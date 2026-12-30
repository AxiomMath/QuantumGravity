import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Boson.LabelDensity
import QG.Approximation.Symbols.Flat

/-! The actual endpoint axes lie in a compact set determined by the reciprocal span. -/

noncomputable section

open Set QG.ScalarModel QG.Boson QG.Approximation

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationSources
open private labelMap from QG.Boson.LabelDensity

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Compact amplitude images of the flat unit sphere in a fixed tensor span. -/
theorem pilotGrazingCompactAxes (c : Constants) (K : ℝ) {ι : Type} [Fintype ι] (G : ι → TT) :
    ∃ A : Set Amp, IsCompact (ampLp '' A) ∧ (∀ a ∈ A, Amplitude a) ∧
    ∀ f ∈ Submodule.span ℝ (Set.range G), flat (f,0) (f,0) = 1 →
      Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0) ∈ A ∧
      Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0) ∈ A := by
  let U := Submodule.span ℝ (Set.range G)
  let T : TT →ₗ[ℝ] SliceL2 := inL2.toLinearMap.comp tensorSlot
  let J : U →ₗ[ℝ] SliceL2 := T.comp U.subtype
  have hJ : Function.Injective J :=
    inL2_injective.comp (LinearMap.inl_injective.comp Subtype.val_injective)
  let V := Submodule.span ℝ (Set.range (T ∘ G))
  let : FiniteDimensional ℝ ↥V := FiniteDimensional.span_of_finite ℝ (finite_range (T ∘ G))
  have hRange : J.range = V := calc
    _ = U.map T := by
      change (T.comp U.subtype).range = U.map T
      rw [LinearMap.range_comp, Submodule.range_subtype]
    _ = _ := by
      change (Submodule.span ℝ (Set.range G)).map T = Submodule.span ℝ (Set.range (T ∘ G))
      rw [Submodule.map_span, ← Set.range_comp]
  let e : U ≃ₗ[ℝ] V := (LinearEquiv.ofInjective J hJ).trans (LinearEquiv.ofEq J.range V hRange)
  let back : V →ₗ[ℝ] TT := U.subtype.comp e.symm.toLinearMap
  let q : V →ₗ[ℝ] Label :=
    Real.sqrt (c.hbar/K) • ((LinearMap.inl ℝ Slice Slice).comp (tensorSlot.comp back))
  let p : V →ₗ[ℝ] Label :=
    Real.sqrt (c.hbar*K) • ((LinearMap.inr ℝ Slice Slice).comp (tensorSlot.comp back))
  let unit := Metric.sphere (0 : V) 1
  have hCompact (L : V →ₗ[ℝ] Label) :
      IsCompact (ampLp '' ((amplitude c.hbar ∘ L) '' unit)) := by
    rw [Set.image_image]
    exact (isCompact_sphere (0 : V) 1).image
      (continuous_subtype_val.comp (LinearMap.toContinuousLinearMap
        ((labelMap c.quantum).comp L)).continuous)
  refine ⟨((amplitude c.hbar ∘ q) '' unit) ∪ ((amplitude c.hbar ∘ p) '' unit), ?_, ?_, ?_⟩
  · rw [Set.image_union]
    exact (hCompact q).union (hCompact p)
  · rintro a (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) <;> exact amplitude_valid c.quantum _
  · intro f hf hFlat
    let f₀ : U := ⟨f, hf⟩
    let v : V := e f₀
    have hBack : back v = f := congrArg Subtype.val (e.symm_apply_apply f₀)
    have hNormSq : ‖inL2 (f,0)‖ ^ 2 = 1 := by
      simpa only [flat_eq_inner, real_inner_self_eq_norm_sq] using hFlat
    have hNorm : ‖inL2 (f,0)‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hNormSq.trans (one_pow 2).symm)
    have hUnit : v ∈ unit := mem_sphere_zero_iff_norm.mpr hNorm
    have hq : q v = Real.sqrt (c.hbar/K) • (((f,0),0) : Label) := by
      simp only [q, LinearMap.smul_apply, LinearMap.comp_apply, tensorSlot, LinearMap.inl_apply, hBack]
    have hp : p v = Real.sqrt (c.hbar*K) • ((0,f,0) : Label) := by
      simp only [p, LinearMap.smul_apply, LinearMap.comp_apply, tensorSlot,
        LinearMap.inl_apply, LinearMap.inr_apply, hBack]
    refine ⟨Or.inl ⟨v, hUnit, ?_⟩, Or.inr ⟨v, hUnit, ?_⟩⟩
    · simp only [Function.comp_apply, hq, amplitude_smul_label]
    · simp only [Function.comp_apply, hp, amplitude_smul_label]

/-- Every installed endpoint basis uses the same compact set for the fixed reciprocal input. -/
theorem PilotGrazingReciprocalInput.compactAxes (c : Constants) (K : ℝ)
    (cutoff : ContDiffBump (0 : Space3)) (N : ℕ) (δ κ₀ B lo hi α U Cgram Agram ε : ℝ)
    (z κ : Space3) :
    ∃ A : Set Amp, IsCompact (ampLp '' A) ∧ (∀ a ∈ A, Amplitude a) ∧
    ∀ (input : PilotGrazingReciprocalInput cutoff N δ κ₀ B lo hi α U Cgram Agram ε z κ)
      {x : Realized c} {w : Field x} {W : PilotGrazingInstalledCosts} {C L d cap err : ℝ}
      {rawBand band : Annulus} {E : BumpFrame w},
      PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band input.tensor E →
      ∀ j, E.q K j ∈ A ∧ E.p K j ∈ A := by
  classical
  by_cases h : Nonempty (PilotGrazingReciprocalInput cutoff N δ κ₀ B lo hi α U Cgram Agram ε z κ)
  · obtain ⟨input₀⟩ := h
    obtain ⟨A, hCompact, hValid, hAxes⟩ := pilotGrazingCompactAxes c K input₀.tensor
    refine ⟨A, hCompact, hValid, ?_⟩
    intro input x w W C L d cap err rawBand band E bank j
    have hSpan : E.tensor j ∈ Submodule.span ℝ (Set.range input.tensor) := by
      rw [← bank.span_eq]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact hAxes _ hSpan ((bank.orthonormal j j).trans (ite_eq_left rfl))
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro input
    exact (h ⟨input⟩).elim

end QG.Scalar.Measurements.Stations
