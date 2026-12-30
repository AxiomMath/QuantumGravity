import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval
import QG.Scalar.Measurements.NullFaces.Flux.PatchLocality
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularColumn
import QG.Scalar.Measurements.Stations.Cells.StationCellWavePull
import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTimeJoint
import QG.Scalar.Measurements.Stations.Waves.StationWavePotential

/-! Transfer the finite separated residual to the odd angular columns. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_const seedMasterReduced_angular_const
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

private theorem launchResidual_column (P : Polynomial ℝ) {Y : Function3}
    (hY : ContDiff ℝ ∞ Y) (m : ModeIndex) :
    stationOddColumn Barriers.modes (QG.Scalar.Laboratory.applyAngularPoly P Y) m =
      P.eval (angular m) * stationOddColumn Barriers.modes Y m := by
  have h := QG.Scalar.Laboratory.applyAngularPoly_coefficient P hY ⟨m.degree,m.component⟩
  change readScalar Barriers.modes m (QG.Scalar.Laboratory.applyAngularPoly P Y) =
    P.eval (angular m) * readScalar Barriers.modes m Y at h
  unfold stationOddColumn
  split_ifs
  · rw [h, mul_assoc]
  · rw [mul_zero]

private theorem launchResidual_const_mul (V Y : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    stationWaveResidual V (fun q => c * Y q) p = c * stationWaveResidual V Y p := by
  have hTime : angularSliceDeriv (fun q => c * Y q) = fun q => c * angularSliceDeriv Y q :=
    funext fun _ => seedMasterReduced_angular_const c
  have hSpace : radialSliceDeriv (fun q => c * Y q) = fun q => c * radialSliceDeriv Y q :=
    funext fun _ => seedMasterReduced_radial_const c
  rw [stationWaveResidual, hTime, hSpace, seedMasterReduced_angular_const,
    seedMasterReduced_radial_const, stationWaveResidual]
  ring

private theorem launchResidual_closed {b : ℝ} {g : ℝ × ℝ → ℝ}
    (hz : ∀ x, g (b,x) = 0) (p : ℝ × ℝ) :
    stationCellPhysicalSource b g p = if p.1+p.2 ≤ b then g (stationCellShear p) else 0 := by
  change (if p.1+p.2 < b then g (p.1+p.2,p.2) else 0) =
    if p.1+p.2 ≤ b then g (p.1+p.2,p.2) else 0
  rcases lt_trichotomy (p.1+p.2) b with ht | ht | ht
  · rw [ite_eq_left ht, ite_eq_left ht.le]
  · simp [ht, hz]
  · rw [ite_eq_right ht.not_gt, ite_eq_right ht.not_ge]

/-- Each residual profile is paired with its angular polynomial, and the
terms are truncated in the physical coordinates of the launch face. -/
theorem stationLaunchResidual {b : ℝ} {u v : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {P : Fin 11 → Polynomial ℝ} {g : Fin 11 → ℝ × ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ Ω ∧
      ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => g i (t,x)) b = 0)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    ∃ Z : Fin 11 → Function3,
      (∀ i, ContDiff ℝ ∞ (Z i) ∧ tsupport (Z i) ⊆ tsupport Y) ∧
      ∀ m : ModeIndex, ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ Ω →
        (∀ z, stationCellWaveOp (fun q =>
          v (q.1-q.2,q.2) + angular m * ((1+q.2^2*u (q.1-q.2,q.2))/q.2^2)) w z =
            ∑ i, (P i).eval (angular m) * g i z) →
        let f := fun z => ∑ i, stationOddColumn Barriers.modes (Z i) m * stationCellPhysicalSource b (g i) z
        let W := fun z => stationOddColumn Barriers.modes Y m * w (stationCellShear z)
        ContDiff ℝ 1 f ∧ ContDiff ℝ ∞ W ∧ tsupport W ⊆ stationCellShear ⁻¹' Ω ∧
          ∀ p : ℝ × ℝ, f p = if p.1+p.2 ≤ b then stationWaveResidual (stationWavePotential id u v m) W p else 0 := by
  let Z (i : Fin 11) := QG.Scalar.Laboratory.applyAngularPoly (P i) Y
  refine ⟨Z, ?_, ?_⟩
  · intro i
    refine ⟨QG.Scalar.Laboratory.applyAngularPoly_smooth (P i) hY, closure_minimal (fun y hy => ?_) (isClosed_tsupport Y)⟩
    by_contra hOff
    exact hy (QG.Scalar.Laboratory.applyAngularPoly_zero_of_eventually_zero (P i) (notMem_tsupport_iff_eventuallyEq.mp hOff))
  intro m w hw hs hOp f W
  let c := stationOddColumn Barriers.modes Y m
  let V := stationWavePotential id u v m
  let Q (z : ℝ × ℝ) := v (z.1-z.2,z.2) + angular m * ((1+z.2^2*u (z.1-z.2,z.2))/z.2^2)
  have hZ (i : Fin 11) : stationOddColumn Barriers.modes (Z i) m = (P i).eval (angular m) * c :=
    launchResidual_column (P i) hY m
  have hSource (i : Fin 11) : ContDiff ℝ 1 (stationCellPhysicalSource b (g i)) :=
    (stationCellZeroTime_joint (hg i).1
      (d := 1) (fun j hj => (hg i).2.2.2 j (hj.trans (by decide)))).2
  have hShear : ContDiff ℝ ∞ (⇑stationCellShear) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_snd
  have hSupport : tsupport (w ∘ stationCellShear) ⊆ stationCellShear ⁻¹' Ω := by
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono hs
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (hSource i)),
    contDiff_const.mul (hw.comp hShear), tsupport_mul_subset_right.trans hSupport, ?_⟩
  have hResidual (p : ℝ × ℝ) : stationWaveResidual V W p =
      ∑ i, stationOddColumn Barriers.modes (Z i) m * g i (stationCellShear p) := by
    obtain ⟨s,x⟩ := p
    have hQ : Q (s+x,x) = V (s,x) := by
      change v (s+x-x,x) + angular m * ((1+x^2*u (s+x-x,x))/x^2) =
        angular m * (1+x^2*u (s,x))/x^2 + v (s,x)
      rw [add_sub_cancel_right]
      ring
    have hPull := stationCellWavePull Q hw s x
    rw [hQ] at hPull
    change stationWaveResidual V (w ∘ stationCellShear) (s,x) =
      stationCellWaveOp Q w (stationCellShear (s,x)) at hPull
    change stationWaveResidual V (fun p => c * (w ∘ stationCellShear) p) (s,x) = _
    rw [launchResidual_const_mul, hPull, hOp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hZ]; ring
  have hFace (i : Fin 11) (x : ℝ) : g i (b,x) = 0 := by
    simpa only [iteratedDeriv_zero] using (hg i).2.2.2 0 (by decide) x
  intro p
  change (∑ i, stationOddColumn Barriers.modes (Z i) m * stationCellPhysicalSource b (g i) p) =
    if p.1+p.2 ≤ b then stationWaveResidual V W p else 0
  simp_rw [launchResidual_closed (hFace _)]
  split_ifs with ht
  · exact (hResidual p).symm
  · simp

end QG.Scalar.Measurements.Stations
