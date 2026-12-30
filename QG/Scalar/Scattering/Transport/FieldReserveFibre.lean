import QG.Scalar.Scattering.Transport.FieldReserveSections

/-! The exact physical reserve lane projections contain the installed
reserve spans in the positive momentum bundle. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open CellReserve RadialDelay LogMass CellProfiles
open BindingSourceBundle (InternalFibre MomentumBundle)
open private cartesian_reserveProfile_cut reserve_shell_momentum reserveProjection_commutes
  from QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeRange
open private exists_trialPositiveProjectionFibre from QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields
open private CellReserve.Data.fourClosed CellReserve.Data.largeClosed from QG.Canonical.CellReserve
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

private theorem reserveLane_preserved_by_momentum {c : Constants} {M : UpperMesh} {ϑ : Cutoff}
    {j n : ℕ} (x : Realized c) (p : Profile c M ϑ j) (hn : 2 ≤ n)
    {shapes : Space3 → Set (Shell n)} (B : Set Space3) (hB : MeasurableSet B)
    {v : x.H.E} (hv : tensorRange x p shapes v) :
    tensorRange x p shapes (x.F.charge.P (Prod.snd ⁻¹' B) v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨hz, u, hu, hw⟩ := hv
  refine ⟨?_, fun P q => if P ∈ B then (1 : ℂ) • u P q else 0, ?_, ?_⟩
  · intro l hl
    filter_upwards [x.F.particles (Prod.snd ⁻¹' B) (measurable_snd hB) l v, hz l hl] with q h₁ h₂
    rw [h₁, h₂]
    simp only [ite_self, Pi.zero_apply]
  · intro P q hq
    simp only [hu P q hq, smul_zero, ite_self]
  · filter_upwards [x.F.particles (Prod.snd ⁻¹' B) (measurable_snd hB) (2+k) v, hw] with q h₁ h₂
    rw [h₁, h₂, cartesian_reserveProfile_cut]
    change (if (freeTotal c.hbar q).2 ∈ B then _ else _) = _
    rw [reserve_shell_momentum]
    simp only [one_smul]

private theorem reserveLane_kills_vacuum {c : Constants} {M : UpperMesh} {ϑ : Cutoff}
    {j n : ℕ} (x : Realized c) (p : Profile c M ϑ j) (hn : 2 ≤ n)
    {shapes : Space3 → Set (Shell n)} {v : x.H.E} (hv : tensorRange x p shapes v) :
    x.F.number.P {(0 : ℝ)} v = 0 := by
  apply wave_extensionality x.F
  intro l
  let C : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hZero : x.F.wave l 0 =ᵐ[volume] 0 := Fields.wave_zero C l
  by_cases hl : l = 0
  · subst l
    filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) 0 v,
      hv.1 0 (by omega), hZero] with q h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [Pi.zero_apply, ite_self]
  · have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) l v, hZero] with q h₁ h₂
    rw [h₁, h₂]
    simp only [mem_singleton_iff, hl', ite_false, Pi.zero_apply]

private theorem ae_reserveLaneProjection_fixes_columns {c : Constants} {M : UpperMesh}
    {j : ℕ} (x : Realized c) (S : Op x.H) (Y : Space3 → Op internalFibreHilbert)
    (hVac : Commute S (x.F.number.P {(0 : ℝ)}))
    (hRep : ∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x S hVac) w
      =ᵐ[volume] fun P => Y P (w P))
    (U : Submodule ℂ x.H.E) (hFix : ∀ v ∈ U, S v = v)
    (u : Bool → ℤ → Bool → ℕ → Space3 → InternalFibre)
    (hSections : ∀ right s odd k (B : Set Space3), MeasurableSet B → B ⊆ {P | eligible c M j P} →
      volume B < ⊤ → ∃ v : trialPositive x, v.val ∈ U ∧
        ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P = B.indicator (u right s odd k) P) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      Y P (u right s odd k P) = u right s odd k P := by
  let B (l : ℕ) := spanningSets (volume : Measure Space3) l ∩ {P | eligible c M j P}
  have hOne (l : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
      ∀ᵐ P : Space3 ∂volume, P ∈ B l → Y P (u right s odd k P) = u right s odd k P := by
    obtain ⟨v, hv, hw⟩ := hSections right s odd k (B l)
      ((measurableSet_spanningSets volume l).inter (measurableSet_eligible c M j)) inter_subset_right
      ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top volume l))
    have hFixed : trialPositiveRestrict x S hVac v = v := Subtype.ext (hFix _ hv)
    have h := hRep (trialPositiveBundle x v)
    rw [trialBundleLift_apply, hFixed] at h
    filter_upwards [h, hw] with P hY hU hP
    change trialPositiveBundle x v P = Y P (trialPositiveBundle x v P) at hY
    rw [hU, indicator_of_mem hP] at hY
    exact hY.symm
  filter_upwards [ae_all_iff.mpr (fun l => ae_all_iff.mpr (fun right =>
    ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun odd => ae_all_iff.mpr (hOne l right s odd)))))]
    with P hP he right s odd k
  have hCover : P ∈ ⋃ l, spanningSets (volume : Measure Space3) l := by
    rw [iUnion_spanningSets]
    exact mem_univ P
  obtain ⟨l, hl⟩ := mem_iUnion.mp hCover
  exact hP l right s odd k ⟨hl, he⟩

private theorem exists_reserveLaneProjectionFibre [MeasurableSpace InternalFibre]
    [BorelSpace InternalFibre] {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}
    (x : Realized c) (V : Data x M ϑ) (p : Profile c M ϑ j) (hn : 2 ≤ n)
    {shapes : Space3 → Set (Shell n)} (U : Submodule ℂ x.H.E) [U.HasOrthogonalProjection]
    (hRange : ∀ v, v ∈ U ↔ tensorRange x p shapes v) (hSub : U ≤ V.space j)
    (u : Bool → ℤ → Bool → ℕ → Space3 → InternalFibre)
    (hSections : ∀ right s odd k (B : Set Space3), MeasurableSet B → B ⊆ {P | eligible c M j P} →
      volume B < ⊤ → ∃ v : trialPositive x, v.val ∈ U ∧
        ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P = B.indicator (u right s odd k) P) :
    let S := U.starProjection
    ∃ Y : Space3 → Op internalFibreHilbert,
      ∃ hVac : Commute S (x.F.number.P {(0 : ℝ)}),
        IsStarProjection S ∧ S * V.R j = S ∧
        (∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x S hVac) w =ᵐ[volume]
          fun P => Y P (w P)) ∧
        (∀ᵐ P ∂volume, IsStarProjection (Y P) ∧ (eligible c M j P → ∀ right s odd k,
          Y P (u right s odd k P) = u right s odd k P)) := by
  let S := U.starProjection
  have hS : IsStarProjection S := isStarProjection_starProjection
  have hLeft : V.R j * S = S := by
    apply ContinuousLinearMap.ext
    intro v
    change V.R j (S v) = S v
    exact Submodule.starProjection_eq_self_iff.mpr (hSub (U.starProjection_apply_mem v))
  have hRight : S * V.R j = S := by
    simpa only [star_mul, hS.2.star_eq, (V.projection j).1.star_eq] using congrArg star hLeft
  have hVac : Commute S (x.F.number.P {(0 : ℝ)}) := by
    apply reserveProjection_commutes (x.F.number.symm _ (measurableSet_singleton _))
    intro v hv
    rw [reserveLane_kills_vacuum x p hn ((hRange v).mp hv)]
    exact U.zero_mem
  have hMom (B : Set Space3) (hB : MeasurableSet B) : Commute S (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    apply reserveProjection_commutes (x.F.charge.symm _ (measurable_snd hB))
    intro v hv
    exact (hRange _).mpr (reserveLane_preserved_by_momentum x p hn B hB ((hRange v).mp hv))
  obtain ⟨Y, _, hY, hRep⟩ := exists_trialPositiveProjectionFibre x S ⟨hS.2, hS.1⟩ hVac hMom
  have hColumns := ae_reserveLaneProjection_fixes_columns x S Y hVac hRep U
    (fun _ hv => Submodule.starProjection_eq_self_iff.mpr hv) u hSections
  exact ⟨Y, hVac, hS, hRight, hRep, hY.and hColumns⟩

/-- The canonical projection for the selected active reserve lane disintegrates
as orthogonal projections containing the fitted span of every axial class. -/
theorem exists_fieldReserveFibre [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {M : UpperMesh} (x : Realized c) (C : Blocks M) (ϑ : Cutoff)
    (hres : 1 ≤ C.Eres) (j : ℕ) (m : Option ℕ) (hj : C.active j)
    (hm : m.elim True (fun n => (C.d j)^8 < (n : ℝ))) :
    let V := physicalReserveData x C ϑ hres
    let S := m.elim (V.R4 j) (V.Rlarge j)
    ∃ Y : Space3 → Op internalFibreHilbert,
      ∃ hVac : Commute S (x.F.number.P {(0 : ℝ)}),
        IsStarProjection S ∧ S * V.R j = S ∧
        (∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x S hVac) w =ᵐ[volume]
          fun P => Y P (w P)) ∧
        (∀ᵐ P ∂volume, IsStarProjection (Y P) ∧ ∀ s odd,
          let R := if eligible c M j P then fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P else 0
          Y P * R = R) := by
  let V := physicalReserveData x C ϑ hres
  cases m with
  | none =>
    let U := V.fourSpace j
    let : CompleteSpace U := (CellReserve.Data.fourClosed V j).completeSpace_coe
    let L := (V.four j hj).lane
    have hRange (v : x.H.E) : v ∈ U ↔ tensorRange x (fourProfile c M ϑ j) (fun _ => unitShapes 4) v := by
      change v ∈ V.fourSpace j ↔ _
      rw [Data.fourSpace, dite_eq_left (show V.blocks.active j from hj)]
      exact L.exactRange v
    have hSub : U ≤ V.space j := le_sup_left.trans (Submodule.le_topologicalClosure _)
    obtain ⟨Y, hVac, hS, hRight, hRep, hY⟩ := exists_reserveLaneProjectionFibre (n := 4) x V _ (by decide)
      U hRange hSub (fun right s odd k => fourReserveInternalColumn c M ϑ j right s odd k)
      (fun right s odd k _ hB hE hFin => exists_fieldFourReserveSection x C ϑ hres j hj right s odd k hB hE hFin)
    refine ⟨Y, hVac, hS, hRight, hRep, ?_⟩
    filter_upwards [hY] with P hP
    refine ⟨hP.1, fun s odd => ?_⟩
    by_cases he : eligible c M j P
    · simp only [ite_eq_left he, fittedReserveClassSpanProjection]
      exact mul_fourReserveSpanProjection_eq c M ϑ j s odd P _ (fun right k => hP.2 he right s odd k)
    · simp only [ite_eq_right he, mul_zero]
  | some n =>
    let U := V.largeSpace j n
    let : CompleteSpace U := (CellReserve.Data.largeClosed V j n).completeSpace_coe
    let L := (V.large j n hj hm).lane
    have hRange (v : x.H.E) : v ∈ U ↔ tensorRange x (largeProfile c M ϑ j n)
        (reserveLargeShapes (c := c) C ϑ j n) v := by
      change v ∈ V.largeSpace j n ↔ _
      rw [Data.largeSpace, dite_eq_left (show V.blocks.active j ∧ (V.blocks.d j)^8 < (n : ℝ) from ⟨hj, hm⟩)]
      exact L.exactRange v
    have hSub : U ≤ V.space j := (le_iSup (V.largeSpace j) n).trans
      (le_sup_right.trans (Submodule.le_topologicalClosure _))
    obtain ⟨Y, hVac, hS, hRight, hRep, hY⟩ := exists_reserveLaneProjectionFibre (n := n + 4) x V _ (by omega)
      U hRange hSub (fun right s odd k => largeReserveInternalColumn (c := c) C ϑ j n right s odd k)
      (fun right s odd k _ hB hE hFin => exists_fieldLargeReserveSection x C ϑ hres j n hj hm right s odd k hB hE hFin)
    refine ⟨Y, hVac, hS, hRight, hRep, ?_⟩
    filter_upwards [hY] with P hP
    refine ⟨hP.1, fun s odd => ?_⟩
    by_cases he : eligible c M j P
    · simp only [ite_eq_left he, fittedReserveClassSpanProjection]
      exact mul_largeReserveSpanProjection_eq (c := c) C ϑ j n s odd P _ (fun right k => hP.2 he right s odd k)
    · simp only [ite_eq_right he, mul_zero]

end QG.Scalar.Scattering
