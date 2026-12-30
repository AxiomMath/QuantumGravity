import QG.Scalar.Fields.Transfers.MovingHardSpectatorCarrier
import QG.Scalar.Fields.Transfers.MovingHardSpectatorDispersion
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFreeAverage

/-! The separated incident column on the exact hard free orbit. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass Canonical.CellFrame

open private spectatorIncoming spectatorIncoming_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private splitPairRowEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRow
open private hardSpectatorSecondOffset_measurable hardSpectatorFrozenEnergy_measurable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorDispersion

private theorem hardOriginalEnergy_measurable (h : ℝ) (j : ℕ) :
    Measurable (fun z : Modes j => (freeTotal h z.1).1) := by
  simp only [freeTotal_time]
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp measurable_fst).norm.const_mul h)

/-- The original hard free multiplier on the labelled mode measure. -/
def hardSpectatorOriginalFree (c : Constants) (j : ℕ) (t : ℝ) :
    Lp ℂ 2 (dm j) ≃ₗᵢ[ℂ] Lp ℂ 2 (dm j) :=
  trialPhaseIsometry (dm j) (φ := fun z : Modes j => -(t * (freeTotal c.hbar z.1).1 / c.hbar))
    (Measurable.neg (Measurable.div ((hardOriginalEnergy_measurable c.hbar j).const_mul t)
      measurable_const))

theorem hardSpectatorOriginalFree_ae (c : Constants) (j : ℕ) (t : ℝ) (u : Lp ℂ 2 (dm j)) :
    ⇑(hardSpectatorOriginalFree c j t u) =ᵐ[dm j]
      fun z => cis (-(t * (freeTotal c.hbar z.1).1 / c.hbar)) * u z :=
  trialPhaseIsometry_ae (dm j) _ u

variable {n l : ℕ}

private theorem hardSpectatorCarrier_shift_free (c : Constants) (q : Shell l)
    (t : ℝ) (u : HardSpectatorL2 (n+1) l) :
    hardSpectatorCarrier (n+2) l
        (hardSpectatorTranslate (n+1) q (hardSpectatorOriginalFree c ((n+2)+l) t u)) =
      hardSpectatorFreePhase c (dm l) measurable_fst q t
        (hardSpectatorCarrier (n+2) l (hardSpectatorTranslate (n+1) q u)) := by
  let C := hardSpectatorCarrier (n+2) l
  let V := hardSpectatorTranslate (n+1) q u
  let U := hardSpectatorTranslate (n+1) q (hardSpectatorOriginalFree c ((n+2)+l) t u)
  let e := spectatorIncoming c (S := Modes l) (n := n)
  let he := spectatorIncoming_preserving c (dm l) (n := n)
  have hshift : ∀ᵐ z ∂dm ((n+2)+l),
      U z = cis (-(t * (freeTotal c.hbar (hardSpectatorShift (n+1) q z).1).1 / c.hbar)) * V z := by
    filter_upwards [hardSpectatorTranslate_ae (n+1) q (hardSpectatorOriginalFree c ((n+2)+l) t u),
      hardSpectatorTranslate_ae (n+1) q u,
      (hardSpectatorShift_preserving (n+1) q).quasiMeasurePreserving.ae
        (hardSpectatorOriginalFree_ae c ((n+2)+l) t u)] with z hU hV hf
    exact hU.trans (hf.trans (congrArg _ hV.symm))
  have hphase d := splitPairActiveSpinPhase_ae c (dm l) false false
    (measurable_const (a := hardSpectatorActiveOffset n q))
    (hardSpectatorSecondOffset_measurable (S := Modes l) c q)
    (hardSpectatorFrozenEnergy_measurable (measurable_fst : Measurable (Prod.fst : Modes l → Shell l)) q)
    t (C V) d
  have h := he.quasiMeasurePreserving.ae (hardSpectatorCarrier_ae_pullback (n+2) l hshift)
  have hU := he.quasiMeasurePreserving.ae (hardSpectatorCarrier_ae (n+2) l U)
  have hV := he.quasiMeasurePreserving.ae (hardSpectatorCarrier_ae (n+2) l V)
  have ha : ∀ᵐ z ∂((dm l).prod (trialSpatialMeasure c)).prod
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)),
      C U (e z) = hardSpectatorFreePhase c (dm l) measurable_fst q t (C V) (e z) := by
    filter_upwards [h, hU, hV, ae_all_iff.mpr hphase] with z hz hu hv hp
    ext d
    change C U (e z) d = hardSpectatorFreePhase c (dm l) measurable_fst q t (C V) (e z) d
    have hd := hp d
    change hardSpectatorFreePhase c (dm l) measurable_fst q t (C V) (e z) d = _ at hd
    rw [hu d, hd, hv d, hz d]
    change cis (-(t * (freeTotal c.hbar (hardSpectatorShift (n+1) q
        (Fin.append (atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2)) z.1.1.1,
          Fin.append d z.1.1.2)).1).1 / c.hbar)) * _ = _
    rw [hardSpectatorShift_cartesian_energy]
    congr 2
    simp only [splitPairRowEnergy, splitPairFibreEnergy]
    field_simp [c.quantum.ne']
  apply Lp.ext
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae ha] with z hz
  simpa only [e.apply_symm_apply] using hz

section Row

variable {m : ℕ} {R B : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (c : Constants) (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hB : ∀ d e z, ‖K d e z‖ ≤ B)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The measured compact Cartesian Wick row on the original incident
and outgoing hard lists. Spectator momenta and spins are unchanged by
the middle row. -/
def hardSpectatorCartesianRow : HardSpectatorL2 (n+1) l →L[ℂ] HardSpectatorL2 m l :=
  (hardSpectatorCarrier (m+1) l).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((spatialTrialActiveSpinRow c (dm l) hE hR hmK hB hK 0).comp
      (hardSpectatorCarrier (n+2) l).toLinearIsometry.toContinuousLinearMap)

/-- The original physical free column escapes the compact Cartesian row
after the complete right spectator cutoff. This is the two-ended limit
on the original hard measure, including every transfer atom. -/
theorem hardSpectatorCartesianRow_separated_decay (r : ℝ) (ϑ : Cutoff)
    (u : HardSpectatorL2 (n+1) l) :
    Tendsto (fun t => hardSpectatorCartesianRow c hE hR hmK hB hK
      (hardSpectatorSeparatedProduct (n+1) l r (hardSpectatorOriginalFree c ((n+2)+l) t u)))
        (cocompact ℝ) (𝓝 0) := by
  refine hardSpectatorSeparatedProduct_decayOnFree r
    (hardSpectatorCartesianRow c hE hR hmK hB hK)
    (fun t => hardSpectatorOriginalFree c ((n+2)+l) t u)
    (B := ‖u‖) (fun t => (LinearIsometryEquiv.norm_map _ _).le) ?_
  intro q
  let O := (hardSpectatorCarrier (m+1) l).symm
  let T := spatialTrialActiveSpinRow c (dm l) hE hR hmK hB hK 0
  have h := (O.continuous.tendsto 0).comp
    (hardSpectator_shiftedRow_decay c (dm l) measurable_fst q hE hR hmK hB hK ϑ
      (hardSpectatorCarrier (n+2) l (hardSpectatorTranslate (n+1) q u)))
  rw [map_zero] at h
  refine h.congr fun t => ?_
  change O (T (hardSpectatorFreePhase c (dm l) measurable_fst q t _)) = O (T _)
  exact congrArg (fun v => O (T v)) (hardSpectatorCarrier_shift_free c q t u).symm

end Row

end QG.Scalar.Fields
