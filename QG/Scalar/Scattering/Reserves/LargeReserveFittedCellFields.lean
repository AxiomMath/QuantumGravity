import QG.Scalar.Scattering.Reserves.LargeReserveInstalledFit
import QG.Scalar.Fields.Occupation.TripleForm

/-! The physical fitted count cuts have measurable orthogonal projection
fields when the rounded fine decision reduces the fitted and count cuts. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass free_fittedCell_eq)
open private countClass countClass_measurable countClass_perm countProjection projection_mul
  shellProjections_commute class_reduces_freeCell fitted_cell_projection from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private fittedCellEvent fittedCellEvent_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
open private trialEvent_commutes_vacuum trialPositiveRestrict_commutes trialBundleLift_local
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private charge_count_commutes trialBundleLift_adjoint
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private isSelfAdjoint_of_idempotent_norm_le_one from QG.Scalar.Fields.Occupation.TripleForm

private theorem shellSetProjection_commutes_number {c : Constants} (x : Realized c)
    (B : ∀ n, Set (Shell n)) (hB : ∀ n, MeasurableSet (B n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) q, q ∘ σ ∈ B n ↔ q ∈ B n)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (CellRegion.shellSetProjection x B hB hσ) (x.F.number.P U) := by
  let T := CellRegion.shellSetProjection x B hB hσ
  let N := x.F.number.P U
  apply ContinuousLinearMap.ext
  intro v
  change T (N v) = N (T v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [CellRegion.shellSetProjection_wave x B hB hσ n (N v),
    CellRegion.shellSetProjection_wave x B hB hσ n v, x.F.count U hU n v, x.F.count U hU n (T v)]
    with q h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  by_cases hq : q ∈ B n <;> by_cases hn : (n : ℝ) ∈ U <;> simp only [hq, hn, ite_true, ite_false]

private theorem exists_trialPositiveProjectionFibre [MeasurableSpace InternalFibre]
    [BorelSpace InternalFibre] {c : Constants} (x : Realized c) (T : Op x.H)
    (hT : CellFrame.IsProjection T) (hVac : Commute T (x.F.number.P {(0 : ℝ)}))
    (hMom : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) :
    ∃ L : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, Measurable (fun P => L P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (L P)) ∧
      ∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hVac) u
        =ᵐ[volume] fun P => L P (u P) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let U := trialPositiveRestrict x T hVac
  let F := trialBundleLift x U
  have hUIdem : U * U = U := by
    apply ContinuousLinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun hT.2 v.val)
  have hUSymm : IsSelfAdjoint U := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.1) v.val w.val
  have hFIdem : F * F = F := by
    change trialBundleLift x U * trialBundleLift x U = trialBundleLift x U
    rw [← trialBundleLift_mul, hUIdem]
  have hFSymm : IsSelfAdjoint F := by
    change F.adjoint = F
    exact (trialBundleLift_adjoint x U).trans (congrArg (trialBundleLift x) hUSymm.adjoint_eq)
  have hLocal (B : Set Space3) (hB : MeasurableSet B) : Commute U (trialMomentumCut x B hB) :=
    trialPositiveRestrict_commutes x hVac _ (hMom B hB)
  obtain ⟨L, hNorm, hMeas, hAction⟩ := exists_momentum_disintegration F (trialBundleLift_local x U hLocal)
  have hIdem : ∀ᵐ P : Space3 ∂volume, L P * L P = L P := by
    apply ae_eq_of_momentumBundle_action
    intro u
    have h := DFunLike.congr_fun hFIdem u
    change F (F u) = F u at h
    filter_upwards [hAction u, hAction (F u)] with P h₁ h₂
    change L P (L P (u P)) = L P (u P)
    rw [← h₁, ← h₂, h]
  have hFNorm : ‖F‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hFIdem, hFSymm⟩
  refine ⟨L, hMeas, ?_, hAction⟩
  exact hIdem.mono fun P hp => ⟨hp, isSelfAdjoint_of_idempotent_norm_le_one hp ((hNorm P).trans hFNorm)⟩

set_option maxHeartbeats 700000 in
/-- Both fitted count-class decisions disintegrate in the physical
positive Fock bundle. The rounded resolution supplies conservation of
spatial momentum and reduction by the fitted carrier and frozen count. -/
theorem exists_fittedLargeReserveCellFields [MeasurableSpace InternalFibre]
    [BorelSpace InternalFibre] {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (j m : ℕ) (hFitted : Commute (fittedProjection d V A) (fittedCell J M j))
    (hCount : Commute (upperCountClass x V.blocks j (some m)) (fittedCell J M j)) :
    let T := fittedProjection d V A * upperCountClass x V.blocks j (some m) * fittedCell J M j
    let F := fittedProjection d V A * upperCountClass x V.blocks j (some m) * cellProjection x M j
    ∃ (hTVac : Commute T (x.F.number.P {(0 : ℝ)})) (hFVac : Commute F (x.F.number.P {(0 : ℝ)}))
      (X Z : Space3 → InternalFibre →L[ℂ] InternalFibre),
      (∀ v, Measurable (fun P => X P v) ∧ Measurable (fun P => Z P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hTVac) u
        =ᵐ[volume] fun P => X P (u P)) ∧
      ∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x F hFVac) u
        =ᵐ[volume] fun P => Z P (u P) := by
  dsimp only
  let Q := upperCountClass x V.blocks j (some m)
  let X := fittedProjection d V A
  let N := x.F.number.P {(0 : ℝ)}
  let T := fittedCell J M j
  let F := cellProjection x M j
  have hN : MeasurableSet ({(0 : ℝ)} : Set ℝ) := measurableSet_singleton _
  have hD := fittedCellEvent_measurable c M j
  have hFree : fittedCell x.F.charge M j = F := free_fittedCell_eq x M j
  have hXQ : Commute X Q := shellProjections_commute x _ _ _ _ _ _
  have hXN : Commute X N := shellSetProjection_commutes_number x _ _ _ hN
  have hQN : Commute Q N := shellSetProjection_commutes_number x _ _ _ hN
  have hTN : Commute T N := trialEvent_commutes_vacuum x A J hOutside hD
  have hFN : Commute F N := by
    rw [← hFree]
    exact charge_count_commutes x hD hN
  have hTVac : Commute (X * Q * T) N := (hXN.mul_left hQN).mul_left hTN
  have hFVac : Commute (X * Q * F) N := (hXN.mul_left hQN).mul_left hFN
  have hXF : Commute X F := by
    rw [← hFree]
    exact CellRegion.shellSetProjection_charge x _ _ _ hD
  have hXQp : CellFrame.IsProjection (X * Q) :=
    projection_mul (fittedProjection_projection d V A) (countProjection x V.blocks j (some m)) hXQ
  have hTp : CellFrame.IsProjection (X * Q * T) :=
    projection_mul hXQp (fitted_cell_projection J j) (hFitted.mul_left hCount)
  have hFp : CellFrame.IsProjection (X * Q * F) := by
    apply projection_mul hXQp
    · rw [← hFree]
      exact fitted_cell_projection x.F.charge j
    · exact hXF.mul_left (class_reduces_freeCell x V.blocks j (some m))
  have hShell (B : Set Space3) (hB : MeasurableSet B) : Commute (X * Q) (x.F.charge.P (Prod.snd ⁻¹' B)) :=
    (CellRegion.shellSetProjection_charge x _ _ _ (measurable_snd hB)).mul_left
      (CellRegion.shellSetProjection_charge x _ _ _ (measurable_snd hB))
  obtain ⟨L, hL, hLp, hLrep⟩ := exists_trialPositiveProjectionFibre x _ hTp hTVac (fun B hB => by
    apply (hShell B hB).mul_left
    rw [← hSpatial B hB]
    exact projectionsCommute J hD (measurable_snd hB))
  obtain ⟨R, hR, hRp, hRrep⟩ := exists_trialPositiveProjectionFibre x _ hFp hFVac (fun B hB => by
    apply (hShell B hB).mul_left
    rw [← hFree]
    exact projectionsCommute x.F.charge hD (measurable_snd hB))
  exact ⟨hTVac, hFVac, L, R, fun v => ⟨hL v, hR v⟩, hLp.and hRp, hLrep, hRrep⟩

end QG.Scalar.Scattering
