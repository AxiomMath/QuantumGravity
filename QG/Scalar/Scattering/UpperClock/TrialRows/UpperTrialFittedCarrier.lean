import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLargeReserveInactive
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFineReserve

/-! The fitted carrier reduces the installed joint decisions. The entire
four-leg and large-count reserve lies in the corresponding fine cell. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering

open RadialDelay UpperClock CellReserve Boson
open private largeTensorRange_reserve_support fourTensorRange_reserve_support
  from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private CellReserve.Data.spaceComplete from QG.Canonical.CellReserve

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable (d : Design c M) (V : CellReserve.Data x M ϑ)
variable (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)

theorem fittedProjection_mul_active : fittedProjection d V A * A.active = A.active := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [fittedProjection_wave d V A n (A.active v)] with k hk
  change x.F.wave n (fittedProjection d V A (A.active v)) k = x.F.wave n (A.active v) k
  change x.F.wave n (fittedProjection d V A (A.active v)) k = _ at hk
  rw [show A.active (A.active v) = A.active v from DFunLike.congr_fun A.projection.2 v] at hk
  simpa only [ite_self] using hk

theorem fittedProjection_commutes_charge {D : Set Four} (hD : MeasurableSet D) :
    Commute (fittedProjection d V A) (x.F.charge.P D) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  let X := fittedProjection d V A
  filter_upwards [fittedProjection_wave d V A n (x.F.charge.P D v),
    fittedProjection_wave d V A n v, A.wave n (x.F.charge.P D v), A.wave n v,
    x.F.particles D hD n v, x.F.particles D hD n (X v)] with k h₁ h₂ h₃ h₄ h₅ h₆
  change x.F.wave n (X (x.F.charge.P D v)) k = x.F.wave n (x.F.charge.P D (X v)) k
  rw [h₁, h₆, h₂, h₃, h₄, h₅]
  split_ifs <;> rfl

/-- The fitted carrier reduces each Borel event on the rounded joint spectrum.
On the active part it is the identity and on the complementary part both
decisions are the corresponding free shell multipliers. -/
theorem fittedProjection_commutes_trialEvent (S : Spectral x.H Four)
    {D : Set Four} (hD : MeasurableSet D) (hReduce : Commute A.active (S.P D))
    (hOutside : S.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) :
    Commute (fittedProjection d V A) (S.P D) := by
  let X := fittedProjection d V A
  let Q := A.active
  let T := S.P D
  let F := x.F.charge.P D
  have hXQ : X * Q = Q := fittedProjection_mul_active d V A
  have hQX : Q * X = Q := by
    have h := congrArg star hXQ
    simpa only [X, Q, star_mul, (fittedProjection_projection d V A).1.star_eq,
      A.projection.1.star_eq] using h
  have hSplit : T = T * Q + F * (1 - Q) := by
    rw [← hOutside, ← mul_add, add_sub_cancel, mul_one]
  have hXTQ : X * (T * Q) = T * Q := by rw [← hReduce.eq, ← mul_assoc, hXQ, hReduce.eq]
  have hTQX : (T * Q) * X = T * Q := by rw [mul_assoc, hQX]
  have hXF : Commute X F := fittedProjection_commutes_charge d V A hD
  have hXU : Commute X (1 - Q) :=
    (Commute.one_right _).sub_right (show Commute X Q from hXQ.trans hQX.symm)
  show X * T = T * X
  rw [hSplit, mul_add, add_mul, hXTQ, hTQX, (hXF.mul_right hXU).eq]

private theorem active_zero_of_reserve_support (v : x.H.E)
    (hv : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → freeReserve c V.blocks k)
    (hA : V.blocks.a ≤ 4) (hFloor : 16 ≤ V.blocks.Eres) (hSoft : 16/V.blocks.a ≤ V.blocks.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1+r)) :
    A.active v = 0 := by
  apply wave_extensionality x.F
  intro n
  let B : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, B] using B.wave_smul n 0 (0 : x.H.E)
  filter_upwards [A.wave n v, hv n, hzero] with k hk hs hz
  rw [hk,hz]
  change _ = (0 : Spins n → ℂ)
  by_cases hn : x.F.wave n v k = 0
  · rw [hn, ite_self]
  · exact ite_eq_right (freeReserve_not_activeSet V.blocks d.windows A.profiles hA hFloor
      hSoft hStage hSlow (hs hn))

private theorem charge_fittedCell_eq_free (j : ℕ) :
    fittedCell x.F.charge M j = cellProjection x M j := by
  let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  let B : Set Four := Prod.fst ⁻¹' cellEvent c M j
  have hD : MeasurableSet D :=
    ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
  have hB : MeasurableSet B := measurable_fst (cellEvent_measurable c M j)
  change x.F.charge.P D = x.F.energy.P (cellEvent c M j)
  rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles D hD n v, x.F.particles B hB n v] with k hd hb
  have he : freeTotal c.hbar k ∈ D ↔ freeTotal c.hbar k ∈ B := by
    change (max (freeTotal c.hbar k).1 ‖(freeTotal c.hbar k).2‖) / c.mass ∈ M.cell j ↔
      (freeTotal c.hbar k).1 / c.mass ∈ M.cell j
    rw [max_eq_left (freeTotal_mem_cone c.quantum.le k)]
  rw [hd, hb, if_congr he rfl rfl]

/-- The exact inactive four-charge law fixes the full closed reserve on the
installed spectrum, including arbitrarily large spectator counts. -/
theorem fittedCell_fullReserve_of_outside (S : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      S.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hA : V.blocks.a ≤ 4) (hFloor : 16 ≤ V.blocks.Eres) (hSoft : 16/V.blocks.a ≤ V.blocks.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1+r)) (j : ℕ) :
    fittedCell S M j * V.R j = V.R j := by
  let T := fittedCell S M j
  let L := (T - 1).ker
  have hL : IsClosed (L : Set x.H.E) := (T - 1).isClosed_ker
  have hF (v : x.H.E) (hv : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → freeReserve c V.blocks k)
      (hc : cellProjection x M j v = v) : v ∈ L := by
    have ha := active_zero_of_reserve_support d V A v hv hA hFloor hSoft hStage hSlow
    let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
    have hD : MeasurableSet D :=
      ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
    have h := DFunLike.congr_fun (hOutside D hD) v
    change T ((1 - A.active) v) = fittedCell x.F.charge M j ((1 - A.active) v) at h
    rw [sub_apply, one_apply_eq_self, ha, sub_zero, charge_fittedCell_eq_free, hc] at h
    change (T - 1) v = 0
    rw [sub_apply, one_apply_eq_self, h, sub_self]
  have h4 : V.fourSpace j ≤ L := by
    intro v hv
    rw [CellReserve.Data.fourSpace] at hv
    split at hv
    next hj =>
      let P := V.four j hj
      have hw := (P.lane.exactRange v).mp hv
      apply hF v _ (reserveTensorRange_cell x P.profile hw)
      intro n
      by_cases hn : n = 4
      · subst n
        exact fourTensorRange_reserve_support V.blocks P hj hw
      · exact (hw.1 n hn).mono fun _ he hne => False.elim (hne he)
    next _ => rw [(Submodule.mem_bot ℂ).mp hv]; exact L.zero_mem
  have hm (m : ℕ) : V.largeSpace j m ≤ L := by
    intro v hv
    rw [CellReserve.Data.largeSpace] at hv
    split at hv
    next hj =>
      let P := V.large j m hj.1 hj.2
      have hw := (P.lane.exactRange v).mp hv
      apply hF v _ (reserveTensorRange_cell x P.profile hw)
      intro n
      by_cases hn : n = m+4
      · subst n
        exact largeTensorRange_reserve_support V.blocks P hj.1 hj.2 hw
      · exact (hw.1 n hn).mono fun _ he hne => False.elim (hne he)
    next _ => rw [(Submodule.mem_bot ℂ).mp hv]; exact L.zero_mem
  have hspace : V.space j ≤ L :=
    Submodule.topologicalClosure_minimal _ (sup_le h4 (iSup_le hm)) hL
  apply ContinuousLinearMap.ext
  intro v
  have hv := hspace ((V.space j).starProjection_apply_mem v)
  change (T - 1) (V.R j v) = 0 at hv
  exact sub_eq_zero.mp hv

end QG.Scalar.Scattering
