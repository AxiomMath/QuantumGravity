import QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeSections

/-! A single physical radial profile envelope controls every axial and
parity reserve in the indicated count and cell. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open CellReserve RadialDelay LogMass CellProfiles
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

local notation "K" => internalFibreHilbert

private theorem ae_fittedFibreEnvelope_fixes_columns {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}
    (x : Realized c) (p : Profile c M ϑ j) (S : Op x.H) (Y : Space3 → Op K)
    (hVac : Commute S (x.F.number.P {(0 : ℝ)}))
    (hRep : ∀ w, trialBundleLift x (trialPositiveRestrict x S hVac) w =ᵐ[volume] fun P => Y P (w P))
    (hFix : ∀ v, tensorRange (n := 2+n) x p (fun _ => univ) v → S v = v)
    (u : Bool → ℤ → Bool → ℕ → Space3 → InternalFibre)
    (hSections : ∀ right s odd k (B : Set Space3), MeasurableSet B → B ⊆ {P | eligible c M j P} →
      volume B < ⊤ → ∃ v : trialPositive x, tensorRange (n := 2+n) x p (fun _ => univ) v.val ∧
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

private theorem reserve_norm_le_classEnvelope (R D Y : Op K)
    (hR : IsStarProjection R) (hD : IsStarProjection D) (hY : IsStarProjection Y)
    (hDR : D * R = R) (hYR : Y * R = R) (v : InternalFibre) : ‖R v‖ ≤ ‖D (Y v)‖ := by
  have hRD : R * D = R := by
    simpa only [star_mul, hR.2.star_eq, hD.2.star_eq] using congrArg star hDR
  have hRY : R * Y = R := by
    simpa only [star_mul, hR.2.star_eq, hY.2.star_eq] using congrArg star hYR
  have h : R * (D * Y) = R := by rw [← mul_assoc, hRD, hRY]
  have hApply : R (D (Y v)) = R v := DFunLike.congr_fun h v
  rw [← hApply]
  simpa only [one_mul] using R.le_of_opNorm_le hR.norm_le (D (Y v))

private theorem fittedReserve_ae_nonzero : ∀ᵐ P : Space3 ∂volume, P ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton 0

set_option maxHeartbeats 850000 in
/-- Reserve-envelope supplier for `fittedFibreAdjoint_decaysOnFree_of_splices`.
The reserve is zero off the eligible region. The projection onto the full
radial profile range fixes the actual left and right localized sequences
and gives constant one in the classwise domination. -/
theorem exists_fittedFibreReserveEnvelope [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {M : UpperMesh} (x : Realized c) (C : Blocks M) (ϑ : Cutoff)
    (j : ℕ) (m : Option ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∃ (S : Op x.H) (Y : Space3 → Op K) (hVac : Commute S (x.F.number.P {(0 : ℝ)})),
      CellFrame.decaysOnFree x S ∧
      (∀ w : MomentumBundle, trialBundleLift x (trialPositiveRestrict x S hVac) w =ᵐ[volume]
        fun P => Y P (w P)) ∧
      ∀ᵐ P : Space3 ∂volume, ∀ s odd v,
        let R := if eligible c M j P then fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P else 0
        ‖R v‖ ≤ ‖(physicalAxialAction P).classProjection (-s) odd (Y P v)‖ := by
  cases m with
  | none =>
    obtain ⟨S, Y, hVac, hDecay, hRep, hY, hFix⟩ :=
      exists_fittedFibreEnvelopeProjection (n := 2) x (fourProfile c M ϑ j)
    have hColumns := ae_fittedFibreEnvelope_fixes_columns (n := 2) x _ S Y hVac hRep hFix
      (fun right s odd k => fourReserveInternalColumn c M ϑ j right s odd k)
      (fun right s odd k B hB he hFin =>
        exists_fourReserveEnvelopeSection x M ϑ j right s odd k (B := B) hB he hFin)
    refine ⟨S, Y, hVac, hDecay, hRep, ?_⟩
    filter_upwards [hColumns, hY, fittedReserve_ae_nonzero,
      ae_fourReserveInternalColumn_mem_class c M ϑ j] with P hc hy hP hClass s odd v
    dsimp only
    by_cases he : eligible c M j P
    · rw [ite_eq_left he]
      change ‖fourReserveSpanProjection c M ϑ j s odd P v‖ ≤ _
      refine reserve_norm_le_classEnvelope _ _ _ (fourReserveSpanProjection_isStarProjection c M ϑ j s odd P)
        ((physicalAxialAction P).classProjection_isStarProjection (-s) odd) hy ?_ ?_ v
      · apply mul_fourReserveSpanProjection_eq
        intro right k
        dsimp only
        rw [AxialAction.classProjection_eq_starProjection]
        exact Submodule.starProjection_eq_self_iff.mpr (hClass hP he right s odd k)
      · exact mul_fourReserveSpanProjection_eq c M ϑ j s odd P _ (fun right k => hc he right s odd k)
    · rw [ite_eq_right he, zero_apply, norm_zero]
      exact norm_nonneg _
  | some m =>
    obtain ⟨S, Y, hVac, hDecay, hRep, hY, hFix⟩ :=
      exists_fittedFibreEnvelopeProjection (n := (m + 1) + 1) x (largeProfile c M ϑ j m)
    have hColumns := ae_fittedFibreEnvelope_fixes_columns (n := (m + 1) + 1) x _ S Y hVac hRep hFix
      (fun right s odd k => largeReserveInternalColumn (c := c) C ϑ j m right s odd k)
      (fun right s odd k B hB he hFin =>
        exists_largeReserveEnvelopeSection x C ϑ j m right s odd k hfloor (B := B) hB he hFin)
    refine ⟨S, Y, hVac, hDecay, hRep, ?_⟩
    filter_upwards [hColumns, hY, fittedReserve_ae_nonzero,
      ae_largeReserveInternalColumn_mem_class (c := c) C ϑ j m hfloor] with P hc hy hP hClass s odd v
    dsimp only
    by_cases he : eligible c M j P
    · rw [ite_eq_left he]
      change ‖largeReserveSpanProjection (c := c) C ϑ j m s odd P v‖ ≤ _
      refine reserve_norm_le_classEnvelope _ _ _ (largeReserveSpanProjection_isStarProjection (c := c) C ϑ j m s odd P)
        ((physicalAxialAction P).classProjection_isStarProjection (-s) odd) hy ?_ ?_ v
      · apply mul_largeReserveSpanProjection_eq
        intro right k
        dsimp only
        rw [AxialAction.classProjection_eq_starProjection]
        exact Submodule.starProjection_eq_self_iff.mpr (hClass hP he right s odd k)
      · exact mul_largeReserveSpanProjection_eq (c := c) C ϑ j m s odd P _ (fun right k => hc he right s odd k)
    · rw [ite_eq_right he, zero_apply, norm_zero]
      exact norm_nonneg _

end QG.Scalar.Scattering
