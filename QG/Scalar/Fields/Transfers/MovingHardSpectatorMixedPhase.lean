import QG.Scalar.Fields.Transfers.MovingHardSpectatorOrbit

/-! Mixed soft and hard Cartesian free escape under a fixed labelled
translation. A spectator transfer may shift the active hard slots while
leaving the active soft slots unchanged. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass Canonical.CellFrame

open private spectatorIncoming spectatorIncoming_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private splitPairRowEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRow
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

variable {n l : ℕ}

/-- Physical translation of an arbitrary labelled momentum list, with the
same spin list and Lebesgue–spin measure. -/
def hardMixedShift {j : ℕ} (δ : Shell j) (p : Modes j) : Modes j := (p.1+δ,p.2)

theorem hardMixedShift_preserving {j : ℕ} (δ : Shell j) :
    MeasurePreserving (hardMixedShift δ) (dm j) (dm j) :=
  (measurePreserving_add_right (volume : Measure (Shell j)) δ).prod (MeasurePreserving.id _)

/-- Physical translation before the hard and soft projections. -/
def hardMixedTranslate {j : ℕ} (δ : Shell j) : Lp ℂ 2 (dm j) →ₗᵢ[ℂ] Lp ℂ 2 (dm j) :=
  Lp.compMeasurePreservingₗᵢ ℂ (hardMixedShift δ) (hardMixedShift_preserving δ)

theorem hardMixedTranslate_ae {j : ℕ} (δ : Shell j) (u : Lp ℂ 2 (dm j)) :
    ⇑(hardMixedTranslate δ u) =ᵐ[dm j] u ∘ hardMixedShift δ :=
  Lp.coeFn_compMeasurePreserving u (hardMixedShift_preserving δ)

private def hardMixedFrozenEnergy (d : Shell n) (q s : Shell l) (p : Shell n) : ℝ :=
  (∑ i, ‖p i + d i‖) + ∑ j, ‖s j+q j‖

private theorem hardMixedFrozenEnergy_measurable (d : Shell n) (q : Shell l) :
    Measurable (fun z : (Modes l × Space3) × Shell n =>
      hardMixedFrozenEnergy d q z.1.1.1 z.2) :=
  (Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp measurable_snd).add_const _).norm).add
    (Finset.measurable_sum _ fun j _ =>
      (((measurable_pi_apply j).comp measurable_fst.fst.fst).add_const _).norm)

private theorem hardMixedSecondOffset_measurable (c : Constants) (b : Space3) :
    Measurable (fun z : (Modes l × Space3) × Shell n => trialPairTotal c z.1.2 z.2 + b) :=
  ((trialPairTotal_measurable c n).comp (measurable_fst.snd.prodMk measurable_snd)).add_const b

/-- The two explicitly retained momenta in the total-momentum chart
receive independently chosen offsets. The other active energies and all
spectator energies enter the frozen phase. -/
theorem hardMixedShift_cartesian_energy (c : Constants) (P k : Space3)
    (d : Shell n) (a b : Space3) (q s : Shell l) (p : Shell n) (e : Spins ((n+2)+l)) :
    (freeTotal c.hbar (hardMixedShift (Fin.append (Fin.snoc (Fin.snoc d a) b) q)
      (Fin.append (atSpatial c P (Fin.snoc p k)) s,e)).1).1 =
    c.hbar * (hardMixedFrozenEnergy d q s p +
      splitPairEnergy false false a (trialPairTotal c P p + b) k) := by
  simp only [freeTotal_time, ← Finset.mul_sum, hardMixedShift, Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, atSpatial_eq_snoc]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h : c.hbar⁻¹ • P - (∑ i : Fin (n+1), (Fin.snoc p k) i) + b =
      trialPairTotal c P p + b - k := by
    rw [trialPairTotal, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    abel
  rw [h]
  simp only [hardMixedFrozenEnergy, splitPairEnergy, Bool.false_eq_true, ite_false, one_mul]
  ring

private theorem hardMixedCarrier_shift_free (c : Constants) (d : Shell n) (a b : Space3)
    (q : Shell l) (t : ℝ) (u : HardSpectatorL2 (n+1) l) :
    let δ := Fin.append (Fin.snoc (Fin.snoc d a) b) q
    hardSpectatorCarrier (n+2) l
        (hardMixedTranslate δ (hardSpectatorOriginalFree c ((n+2)+l) t u)) =
      splitPairActiveSpinPhase c (dm l) false false (measurable_const (a := a))
        (hardMixedSecondOffset_measurable c b) (hardMixedFrozenEnergy_measurable d q) t
        (hardSpectatorCarrier (n+2) l (hardMixedTranslate δ u)) := by
  let δ := Fin.append (Fin.snoc (Fin.snoc d a) b) q
  let C := hardSpectatorCarrier (n+2) l
  let V := hardMixedTranslate δ u
  let U := hardMixedTranslate δ (hardSpectatorOriginalFree c ((n+2)+l) t u)
  let e := spectatorIncoming c (S := Modes l) (n := n)
  let he := spectatorIncoming_preserving c (dm l) (n := n)
  have hshift : ∀ᵐ z ∂dm ((n+2)+l),
      U z = cis (-(t * (freeTotal c.hbar (hardMixedShift δ z).1).1 / c.hbar)) * V z := by
    filter_upwards [hardMixedTranslate_ae δ (hardSpectatorOriginalFree c ((n+2)+l) t u),
      hardMixedTranslate_ae δ u,
      (hardMixedShift_preserving δ).quasiMeasurePreserving.ae
        (hardSpectatorOriginalFree_ae c ((n+2)+l) t u)] with z hU hV hf
    exact hU.trans (hf.trans (congrArg _ hV.symm))
  have hphase s := splitPairActiveSpinPhase_ae c (dm l) false false
    (measurable_const (a := a)) (hardMixedSecondOffset_measurable c b)
    (hardMixedFrozenEnergy_measurable d q) t (C V) s
  have h := he.quasiMeasurePreserving.ae (hardSpectatorCarrier_ae_pullback (n+2) l hshift)
  have hU := he.quasiMeasurePreserving.ae (hardSpectatorCarrier_ae (n+2) l U)
  have hV := he.quasiMeasurePreserving.ae (hardSpectatorCarrier_ae (n+2) l V)
  let A := splitPairActiveSpinPhase c (dm l) false false (measurable_const (a := a))
    (hardMixedSecondOffset_measurable c b) (hardMixedFrozenEnergy_measurable d q) t
  have ha : ∀ᵐ z ∂((dm l).prod (trialSpatialMeasure c)).prod
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)), C U (e z) = A (C V) (e z) := by
    filter_upwards [h, hU, hV, ae_all_iff.mpr hphase] with z hz hu hv hp
    ext s
    change C U (e z) s = A (C V) (e z) s
    have hs := hp s
    change A (C V) (e z) s = _ at hs
    rw [hu s, hs, hv s, hz s]
    change cis (-(t * (freeTotal c.hbar (hardMixedShift δ
        (Fin.append (atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2)) z.1.1.1,
          Fin.append s z.1.1.2)).1).1 / c.hbar)) * _ = _
    rw [hardMixedShift_cartesian_energy]
    congr 2
    simp only [splitPairRowEnergy, splitPairFibreEnergy]
    field_simp [c.quantum.ne']
  apply Lp.ext
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae ha] with z hz
  simpa only [e.apply_symm_apply] using hz

variable {m : ℕ} {R C : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (c : Constants) (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- A compact mixed active row has both free limits after every fixed
labelled transfer, including transfers that act on hard slots alone. -/
theorem hardMixedCartesianRow_shifted_decay (ϑ : Cutoff) (d : Shell n) (a b : Space3)
    (q : Shell l) (u : HardSpectatorL2 (n+1) l) :
    Tendsto (fun t => hardSpectatorCartesianRow c hE hR hmK hC hK
      (hardMixedTranslate (Fin.append (Fin.snoc (Fin.snoc d a) b) q)
        (hardSpectatorOriginalFree c ((n+2)+l) t u))) (cocompact ℝ) (𝓝 0) := by
  let O := (hardSpectatorCarrier (m+1) l).symm
  let T := spatialTrialActiveSpinRow c (dm l) hE hR hmK hC hK 0
  let V := hardSpectatorCarrier (n+2) l
    (hardMixedTranslate (Fin.append (Fin.snoc (Fin.snoc d a) b) q) u)
  have h := spatialTrialActiveSpinRow_splitPair_tendsto c (dm l) hE hR hmK hC hK
    false false (measurable_const (a := a)) (hardMixedSecondOffset_measurable c b)
    (hardMixedFrozenEnergy_measurable d q) ϑ
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ hn => (hn rfl).elim) V
  have h' := (O.continuous.tendsto 0).comp h
  rw [map_zero] at h'
  refine h'.congr fun t => ?_
  exact congrArg (fun v => O (T v)) (hardMixedCarrier_shift_free c d a b q t u).symm

end QG.Scalar.Fields
