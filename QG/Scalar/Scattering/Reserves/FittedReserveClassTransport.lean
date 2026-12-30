import QG.Scalar.Scattering.Reserves.LargeReserveInstalledFit

/-! Both physical reserve lanes lie in the corresponding installed
trial and free count-class fields. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass free_fittedCell_eq)
open private countClass smallLegCount fixes_count_class wave_supported_in_cell
  from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedProjection_fixes_supported from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private ae_freeCellInternalCut_column from QG.Scalar.Scattering.Reserves.FourReserveTrialClosure
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile
open private ae_fibre_fixes_supportedLargeReserve fittedCell_fixes_supportedReserve
  from QG.Scalar.Scattering.Reserves.LargeReserveInstalledFibre
open private upperCountClass_fixes_supportedLargeReserve from QG.Scalar.Scattering.Reserves.LargeReserveInstalledFit

local notation "K" => internalFibreHilbert

/-- The coarse class uses the closed four-particle reserve span. Each
higher class uses the closed span at its particular frozen count. -/
def fittedReserveClassSpanProjection {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : LogMass.Cutoff) (j : ℕ) (m : Option ℕ) (s : ℤ) (odd : Bool) (P : Space3) : Op K :=
  match m with
  | none => fourReserveSpanProjection c M ϑ j s odd P
  | some m => largeReserveSpanProjection (c := c) C ϑ j m s odd P

private theorem ae_fibre_fixes_supportedFourReserve {c : Constants} (x : Realized c)
    (M : UpperMesh) (ϑ : LogMass.Cutoff) (j : ℕ)
    (T : trialPositive x →L[ℂ] trialPositive x) (X : Space3 → Op K)
    (hRep : ∀ u : MomentumBundle, trialBundleLift x T u =ᵐ[volume] fun P => X P (u P))
    (hFix : ∀ v : trialPositive x, trialOccupationFour x v = v → trialFreeCell x M j v = v → T v = v) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ s odd,
      X P * fourReserveSpanProjection c M ϑ j s odd P = fourReserveSpanProjection c M ϑ j s odd P := by
  let B (n : ℕ) := spanningSets (volume : Measure Space3) n ∩ {P | eligible c M j P}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_spanningSets volume n).inter (measurableSet_eligible c M j)
  have hFin (n : ℕ) : volume (B n) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top volume n)
  have hOne (n : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
      ∀ᵐ P : Space3 ∂volume, P ∈ B n →
        let u := fourReserveInternalColumn c M ϑ j right s odd k P
        X P u = u := by
    obtain ⟨v, hFour, hv⟩ := exists_fourReservePhysicalSection x M ϑ j right s odd k
      (hB n) inter_subset_right (hFin n)
    have hFree : trialFreeCell x M j v = v := by
      apply (trialPositiveBundle x).injective
      apply Lp.ext
      filter_upwards [trialPositiveBundle_freeCell x M j v, hv, ae_freeCellInternalCut_column c M ϑ j]
        with P h₁ h₂ h₃
      rw [h₁, h₂]
      by_cases hp : P ∈ B n
      · rw [indicator_of_mem hp]
        exact h₃ hp.2 right s odd k
      · rw [indicator_of_notMem hp, map_zero]
    have hr := hRep (trialPositiveBundle x v)
    rw [trialBundleLift_apply, hFix v hFour hFree] at hr
    filter_upwards [hr, hv] with P h₁ h₂ hP
    change trialPositiveBundle x v P = X P (trialPositiveBundle x v P) at h₁
    rw [h₂, indicator_of_mem hP] at h₁
    exact h₁.symm
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun right =>
    ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun odd => ae_all_iff.mpr (hOne n right s odd)))))]
    with P hP hEligible s odd
  apply mul_fourReserveSpanProjection_eq
  have hCover : P ∈ ⋃ n, spanningSets (volume : Measure Space3) n := by
    rw [iUnion_spanningSets]
    exact mem_univ P
  obtain ⟨n, hn⟩ := mem_iUnion.mp hCover
  exact fun right k => hP n right s odd k ⟨hn, hEligible⟩

private theorem fittedCount_fixes_fourSection
    {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j : ℕ)
    (hj : V.blocks.active j) (hSize : (4 : ℝ) ≤ (V.blocks.d j)^8) (v : trialPositive x)
    (hFour : trialOccupationFour x v = v) (hFree : trialFreeCell x M j v = v) :
    fittedProjection d V A (upperCountClass x V.blocks j none v.val) = v.val := by
  have hv4 : x.F.number.P {(4 : ℝ)} v.val = v.val := congrArg Subtype.val hFour
  have hvE : cellProjection x M j v.val = v.val := congrArg Subtype.val hFree
  have hn4 (n : ℕ) : ∀ᵐ k : Shell n ∂volume, x.F.wave n v.val k ≠ 0 → n = 4 := by
    have hN := x.F.count {(4 : ℝ)} (measurableSet_singleton _) n v.val
    rw [hv4] at hN
    filter_upwards [hN] with k hk hne
    by_contra hn
    have h : (n : ℝ) ∉ ({4} : Set ℝ) := by
      rw [mem_singleton_iff]
      exact fun he => hn (by exact_mod_cast he)
    rw [ite_eq_right h] at hk
    exact hne hk
  have hClass : upperCountClass x V.blocks j none v.val = v.val := by
    apply fixes_count_class
    intro n
    filter_upwards [hn4 n] with k hk hne
    have hLen : smallLegCount c (V.blocks.d j) k ≤ n :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hLen' : (smallLegCount c (V.blocks.d j) k : ℝ) ≤ 4 := by
      have h : smallLegCount c (V.blocks.d j) k ≤ 4 := (hk hne) ▸ hLen
      exact_mod_cast h
    exact hLen'.trans hSize
  rw [hClass]
  apply fittedProjection_fixes_supported
  intro n
  filter_upwards [hn4 n, wave_supported_in_cell hvE n] with k hn hc hne
  exact ⟨j, hj, hc hne, Or.inl (hn hne)⟩

set_option maxHeartbeats 800000 in
/-- On the eligible momenta the common reserve is fixed by the fitted
trial field, the free field and its axial/parity class projection. -/
theorem ae_fittedReserveClassSpanProjection_fixed
    {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hA : V.blocks.a ≤ 4) (hFloor : 16 ≤ V.blocks.Eres) (hSoft : 16 / V.blocks.a ≤ V.blocks.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (j : ℕ) (m : Option ℕ) (hj : V.blocks.active j)
    (hm : match m with | none => (4 : ℝ) ≤ (V.blocks.d j)^8 | some n => (V.blocks.d j)^8 < (n : ℝ))
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (X Z : Space3 → Op K)
    (hTVac : Commute
      (fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j)
      (x.F.number.P {(0 : ℝ)}))
    (hUVac : Commute
      (fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j)
      (x.F.number.P {(0 : ℝ)}))
    (hXrep : ∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x _ hTVac) u
      =ᵐ[volume] fun P => X P (u P))
    (hZrep : ∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x _ hUVac) u
      =ᵐ[volume] fun P => Z P (u P)) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ s odd,
      let R := fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P
      X P * R = R ∧ Z P * R = R ∧ (physicalAxialAction P).classProjection (-s) odd * R = R := by
  cases m with
  | none =>
    have hTrial := ae_fibre_fixes_supportedFourReserve x M ϑ j _ X hXrep (fun v h4 hE => by
      apply Subtype.ext
      have hv4 : x.F.number.P {(4 : ℝ)} v.val = v.val := congrArg Subtype.val h4
      have hvE : cellProjection x M j v.val = v.val := congrArg Subtype.val hE
      have hCell := DFunLike.congr_fun (fittedCell_fourOccupation_of_outside (M := M) A J hOutside j) v.val
      change fittedCell J M j (x.F.number.P {(4 : ℝ)} v.val) =
        cellProjection x M j (x.F.number.P {(4 : ℝ)} v.val) at hCell
      rw [hv4, hvE] at hCell
      change fittedProjection d V A (upperCountClass x V.blocks j none (fittedCell J M j v.val)) = v.val
      rw [hCell]
      exact fittedCount_fixes_fourSection d V A j hj hm v h4 hE)
    have hFree := ae_fibre_fixes_supportedFourReserve x M ϑ j _ Z hZrep (fun v h4 hE => by
      apply Subtype.ext
      change fittedProjection d V A (upperCountClass x V.blocks j none (cellProjection x M j v.val)) = v.val
      rw [show cellProjection x M j v.val = v.val from congrArg Subtype.val hE]
      exact fittedCount_fixes_fourSection d V A j hj hm v h4 hE)
    filter_upwards [hTrial, hFree, ae_fourReserveSpanProjection_fittedClass d V A j hj] with P ht hz hc hp s odd
    exact ⟨ht hp s odd, hz hp s odd, (hc hp.1 hp s odd).2⟩
  | some m =>
    have hFix (v : trialPositive x)
        (hs : ∀ n, ∀ᵐ q : Shell n ∂volume, x.F.wave n v.val q ≠ 0 →
          freeReserve c V.blocks q ∧ energy c q ∈ M.cell j)
        (hz : ∀ n ≠ (2 + (m + 1)) + 1, x.F.wave n v.val =ᵐ[volume] 0) :
        fittedProjection d V A (upperCountClass x V.blocks j (some m) v.val) = v.val := by
      rw [upperCountClass_fixes_supportedLargeReserve V.blocks j m hm v.val hs hz]
      exact fittedProjection_fixes_supported d V A v (fun n => (hs n).mono fun _ h hv => (h hv).1)
    have hTrial := ae_fibre_fixes_supportedLargeReserve x V.blocks ϑ j m hfloor hj hm _ X hXrep (fun v hs hz => by
      apply Subtype.ext
      change fittedProjection d V A (upperCountClass x V.blocks j (some m) (fittedCell J M j v.val)) = v.val
      rw [fittedCell_fixes_supportedReserve x V.blocks A J hOutside hA hFloor hSoft hStage hSlow j v hs]
      exact hFix v hs hz)
    have hFree := ae_fibre_fixes_supportedLargeReserve x V.blocks ϑ j m hfloor hj hm _ Z hZrep (fun v hs hz => by
      apply Subtype.ext
      change fittedProjection d V A (upperCountClass x V.blocks j (some m) (cellProjection x M j v.val)) = v.val
      rw [← free_fittedCell_eq x M j,
        fittedCell_fixes_supportedReserve x V.blocks A x.F.charge (fun _ _ => rfl)
          hA hFloor hSoft hStage hSlow j v hs]
      exact hFix v hs hz)
    filter_upwards [hTrial, hFree, ae_largeReserveSpanProjection_fittedClass d V A j m hfloor hj hm]
      with P ht hz hc hp s odd
    exact ⟨ht hp s odd, hz hp s odd, (hc hp.1 hp s odd).2⟩

end QG.Scalar.Scattering
