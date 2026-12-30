import QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

/-! Measured fitted count fields with representatives supported on the
eligible physical momenta of their cell. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open BindingSourceFubini (indicatorL2 indicatorL2_ae)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass free_fittedCell_eq)
open private countProjection projection_mul shellProjections_commute class_reduces_freeCell
  fitted_cell_projection from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fittedCellEvent fittedCellEvent_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
open private trialEvent_commutes_vacuum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private charge_count_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private shellSetProjection_commutes_number exists_trialPositiveProjectionFibre
  from QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

private theorem fittedCell_momentumSupport {c : Constants} {x : Realized c} {M : UpperMesh}
    (J : Spectral x.H Four)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) (j : ℕ) :
    x.F.charge.P (Prod.snd ⁻¹' {P | ‖P‖ / c.mass < M.edge (j+1)}) * fittedCell J M j =
      fittedCell J M j := by
  let B : Set Space3 := {P | ‖P‖ / c.mass < M.edge (j+1)}
  have hB : MeasurableSet B := measurableSet_lt (measurable_norm.div_const _) measurable_const
  have hE : fittedCellEvent c M j ⊆ Prod.snd ⁻¹' B := by
    intro p hp
    change ‖p.2‖ / c.mass < M.edge (j+1)
    exact (div_le_div_of_nonneg_right (le_max_right p.1 ‖p.2‖) (delayMass_pos c).le).trans_lt hp.2
  change x.F.charge.P (Prod.snd ⁻¹' B) * J.P (fittedCellEvent c M j) = _
  rw [← hSpatial B hB, ← J.inter _ _ (measurable_snd hB) (fittedCellEvent_measurable c M j),
    inter_eq_right.mpr hE]
  rfl

private theorem ae_fittedField_eq_eligibleCut {c : Constants} (x : Realized c) (M : UpperMesh)
    (j : ℕ) (T : Op x.H) (hVac : Commute T (x.F.number.P {(0 : ℝ)}))
    (hT : x.F.charge.P (Prod.snd ⁻¹' {P | ‖P‖ / c.mass < M.edge (j+1)}) * T = T)
    (X : Space3 → Op internalFibreHilbert)
    (hRep : ∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hVac) u
      =ᵐ[volume] fun P => X P (u P)) :
    ∀ᵐ P : Space3 ∂volume, X P = if eligible c M j P then X P else 0 := by
  let B : Set Space3 := {P | ‖P‖ / c.mass < M.edge (j+1)}
  have hB : MeasurableSet B := measurableSet_lt (measurable_norm.div_const _) measurable_const
  let U := trialPositiveRestrict x T hVac
  have hUB (v : trialPositive x) : trialMomentumCut x B hB (U v) = U v :=
    Subtype.ext (DFunLike.congr_fun hT v.val)
  apply ae_eq_of_momentumBundle_action
  intro u
  let v := (trialPositiveBundle x).toContinuousLinearMap.adjoint u
  let w := trialPositiveBundle x (U v)
  have hW : w = indicatorL2 hB w := by
    simpa only [hUB] using trialPositiveBundle_momentumCut x B hB (U v)
  have h0 : ∀ᵐ P : Space3 ∂volume, P ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change volume ({0} : Set Space3) = 0
    exact measure_singleton 0
  have hAct := hRep u
  change w =ᵐ[volume] _ at hAct
  have hInd := indicatorL2_ae hB w
  rw [← hW] at hInd
  filter_upwards [hAct, hInd, h0] with P hP hi hne
  change X P (u P) = (if eligible c M j P then X P else 0) (u P)
  by_cases hp : P ∈ B
  · rw [ite_eq_left (show eligible c M j P from ⟨hne, hp⟩)]
  · rw [indicator_of_notMem hp] at hi
    rw [ite_eq_right (fun he => hp he.2), zero_apply, ← hP, hi]

set_option maxHeartbeats 850000 in
/-- For either frozen count class, the fitted global decisions have
measurable orthogonal projection fields which vanish off eligibility. -/
theorem exists_fittedReserveCountFields [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (j : ℕ) (m : Option ℕ) (hFitted : Commute (fittedProjection d V A) (fittedCell J M j))
    (hCount : Commute (upperCountClass x V.blocks j m) (fittedCell J M j)) :
    let T := fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j
    ∃ (hTVac : Commute T (x.F.number.P {(0 : ℝ)})) (hUVac : Commute U (x.F.number.P {(0 : ℝ)}))
      (X Z : Space3 → Op internalFibreHilbert),
      (∀ v, Measurable (fun P => X P v) ∧ Measurable (fun P => Z P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hTVac) u
        =ᵐ[volume] fun P => X P (u P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x U hUVac) u
        =ᵐ[volume] fun P => Z P (u P)) ∧
      ∀ P : Space3, ¬eligible c M j P → X P = 0 ∧ Z P = 0 := by
  dsimp only
  let Q := upperCountClass x V.blocks j m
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
  have hUVac : Commute (X * Q * F) N := (hXN.mul_left hQN).mul_left hFN
  have hXF : Commute X F := by
    rw [← hFree]
    exact CellRegion.shellSetProjection_charge x _ _ _ hD
  have hXQp : CellFrame.IsProjection (X * Q) :=
    projection_mul (fittedProjection_projection d V A) (countProjection x V.blocks j m) hXQ
  have hTp : CellFrame.IsProjection (X * Q * T) :=
    projection_mul hXQp (fitted_cell_projection J j) (hFitted.mul_left hCount)
  have hFp : CellFrame.IsProjection (X * Q * F) := by
    apply projection_mul hXQp
    · rw [← hFree]
      exact fitted_cell_projection x.F.charge j
    · exact hXF.mul_left (class_reduces_freeCell x V.blocks j m)
  have hShell (B : Set Space3) (hB : MeasurableSet B) : Commute (X * Q) (x.F.charge.P (Prod.snd ⁻¹' B)) :=
    (CellRegion.shellSetProjection_charge x _ _ _ (measurable_snd hB)).mul_left
      (CellRegion.shellSetProjection_charge x _ _ _ (measurable_snd hB))
  obtain ⟨L, hL, hLp, hLrep⟩ := exists_trialPositiveProjectionFibre x _ hTp hTVac (fun B hB => by
    apply (hShell B hB).mul_left
    rw [← hSpatial B hB]
    exact projectionsCommute J hD (measurable_snd hB))
  obtain ⟨R, hR, hRp, hRrep⟩ := exists_trialPositiveProjectionFibre x _ hFp hUVac (fun B hB => by
    apply (hShell B hB).mul_left
    rw [← hFree]
    exact projectionsCommute x.F.charge hD (measurable_snd hB))
  let B : Set Space3 := {P | ‖P‖ / c.mass < M.edge (j+1)}
  let DB := x.F.charge.P (Prod.snd ⁻¹' B)
  have hB : MeasurableSet B := measurableSet_lt (measurable_norm.div_const _) measurable_const
  have hBT : DB * T = T := fittedCell_momentumSupport J hSpatial j
  have hBF : DB * F = F := by
    rw [← hFree]
    exact fittedCell_momentumSupport x.F.charge (fun _ _ => rfl) j
  have hCut (N : Op x.H) (hN : DB * N = N) : DB * (X * Q * N) = X * Q * N := by
    rw [← mul_assoc, (hShell B hB).symm.eq, mul_assoc, hN]
  have hLcut := ae_fittedField_eq_eligibleCut x M j _ hTVac (hCut T hBT) L hLrep
  have hRcut := ae_fittedField_eq_eligibleCut x M j _ hUVac (hCut F hBF) R hRrep
  let L' (P : Space3) : Op internalFibreHilbert := if eligible c M j P then L P else 0
  let R' (P : Space3) : Op internalFibreHilbert := if eligible c M j P then R P else 0
  have hMeas (Y : Space3 → Op internalFibreHilbert) (hY : ∀ v, Measurable (fun P => Y P v))
      (v : InternalFibre) : Measurable (fun P => (if eligible c M j P then Y P else 0) v) := by
    have he (P : Space3) : (if eligible c M j P then Y P else 0) v =
        {P | eligible c M j P}.indicator (fun P => Y P v) P := by
      by_cases hp : eligible c M j P <;> simp [hp]
    simp_rw [he]
    exact (hY v).indicator (measurableSet_eligible c M j)
  refine ⟨hTVac, hUVac, L', R', fun v => ⟨hMeas L hL v, hMeas R hR v⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hLp, hRp, hLcut, hRcut] with P hl hr heL heR
    change L P = L' P at heL
    change R P = R' P at heR
    rw [← heL, ← heR]
    exact ⟨hl, hr⟩
  · intro u
    exact (hLrep u).trans (hLcut.mono fun P hp => DFunLike.congr_fun hp (u P))
  · intro u
    exact (hRrep u).trans (hRcut.mono fun P hp => DFunLike.congr_fun hp (u P))
  · intro P hp
    exact ⟨ite_eq_right hp, ite_eq_right hp⟩

end QG.Scalar.Scattering
