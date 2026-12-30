import QG.Scalar.Geometry.ForwardRates.ForwardScalarWeakDerivative
import QG.Scalar.Geometry.Radial.Evolution.RadialInstalledEntranceReading
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePlane

/-! All spatial derivatives of the native ADM rates follow from the
joint smoothness and time equations on the original open slab. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed
open private slabNativeRow slabNativeRow_eq_affine from QG.Scalar.Geometry.Radial.Evolution.RadialInstalledEntranceReading
open private scalarConfigurationRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
open private scalarMomentumRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

private theorem sliceTimeDeriv_smooth {I : Set ℝ} (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) {F : ℝ × Space3 → ℝ}
    (hF : ∀ n : ℕ, ContDiffOn ℝ n F (I ×ˢ univ))
    {D : Function3} (hD : ∀ x, HasDerivAt (fun s => F (s,x)) (D x) t)
    (n : ℕ) : ContDiff ℝ n D := by
  have hc := contDiffOn_timeDeriv_of_joint hI (n := n)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hF (n+1))
  let G (x : Space3) : ℝ × Space3 := (t,x)
  have hG : ContDiff ℝ n G := contDiff_const.prodMk contDiff_id
  have hMap : MapsTo G univ (I ×ˢ univ) := fun x _ => ⟨ht,mem_univ x⟩
  have h := hc.comp hG.contDiffOn hMap
  rw [contDiffOn_univ] at h
  have he : (fun p : ℝ × Space3 => deriv (fun s => F (s,p.2)) p.1) ∘ G = D :=
    funext fun x => (hD x).deriv
  rwa [he] at h

private theorem forward_momentum_joint_all {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (i j : Axis) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 =>
      spatialMomentum units (f p.1) (solve p.1 (f p.1)) p.2 i j) (I ×ˢ univ) := by
  let Y (s : ℝ) := (solve s (f s)).1.2
  have hY (j : Axis) : ContDiffOn ℝ (n+1 : ℕ) (fun p : ℝ × Space3 => Y p.1 j p.2)
      (I ×ˢ univ) := by
    obtain ⟨i, hi⟩ := coordinateSlot_surjective (false, some j)
    simpa only [← auxiliarySlot_coordinateSlot, hi, auxiliarySlot, Y] using
      (hSlab.1 (n+1)).2.1 i.val
  have hD (i j : Axis) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => partialD (Y p.1 j) i p.2) (I ×ˢ univ) :=
    contDiffOn_partialD_of_joint hI (n := n)
      (by simpa only [Nat.cast_add,Nat.cast_one] using hY j) i
  have hV := ((hSlab.1 n).2.2 (tt i j)).2
  simp only [spatialMomentum, Matrix.of_apply]
  exact (((hV.div_const units.kappa).add (hD j i)).add (hD i j)).sub
    (contDiffOn_const.mul (ContDiffOn.sum (s := Finset.univ) fun k _ => hD k k))

private theorem forward_metric_joint_all {I : Set ℝ}
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (i j : Axis) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 =>
      spatialMetric units (f p.1) (solve p.1 (f p.1)) p.2 i j) (I ×ˢ univ) := by
  let a (p : ℝ × Space3) := (solve p.1 (f p.1)).1.1 p.2
  have ha : ContDiffOn ℝ n a (I ×ˢ univ) := by
    obtain ⟨slot,hSlot⟩ := coordinateSlot_surjective (false,none)
    simpa only [← auxiliarySlot_coordinateSlot,hSlot,auxiliarySlot,a] using
      (hSlab.1 n).2.1 slot.val
  have hq := ((hSlab.1 n).2.2 (tt i j)).1
  change ContDiffOn ℝ n (fun p : ℝ × Space3 =>
    (1 + a p) * kr i j + units.kappa * position (f p.1) (tt i j) p.2) (I ×ˢ univ)
  exact ((contDiffOn_const.add ha).mul contDiffOn_const).add (contDiffOn_const.mul hq)

theorem radial_slab_native_row_smooth {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {t : ℝ} (ht : t ∈ I) (c : Component) (q : Option Axis) (n : ℕ) :
    ContDiff ℝ n (slabNativeRow f solve t c q) := by
  have hAdm (x : Space3) := ((hSlab.2 t ht).2.2.2 x).1
  rcases c with ⟨i,j⟩ | ⟨⟩
  · cases q with
    | none =>
      apply sliceTimeDeriv_smooth hI ht
        (F := fun p => units.kappa * spatialMomentum units (f p.1) (solve p.1 (f p.1)) p.2 i j)
        (fun k => contDiffOn_const.mul (forward_momentum_joint_all hI hSlab i j k)) _ n
      intro x
      simpa only [Energy.momentum_data, slabNativeRow, forwardTensorMomentumRate, Pi.smul_apply,
        smul_eq_mul] using ((hAdm x).1 i j).2.const_mul units.kappa
    | some k =>
      exact partialD_smooth
        (sliceTimeDeriv_smooth hI ht
          (F := fun p => units.kappa⁻¹ * spatialMetric units (f p.1) (solve p.1 (f p.1)) p.2 i j)
          (fun l => contDiffOn_const.mul (forward_metric_joint_all hSlab i j l))
          (fun x => ((hAdm x).1 i j).1.const_mul units.kappa⁻¹) (n+1)) k
  · cases q with
    | none =>
      exact sliceTimeDeriv_smooth hI ht (fun k => ((hSlab.1 k).2.2 sc).2)
        (fun x => (hAdm x).2.2) n
    | some k =>
      exact partialD_smooth
        (sliceTimeDeriv_smooth hI ht (fun l => ((hSlab.1 l).2.2 sc).1)
          (fun x => (hAdm x).2.1) (n+1)) k

/-- The nearby selected solver at a fixed date has smooth native ADM rows
along the literal affine launch. The flow gives the smooth representative
and the chart congruence rule descends it to the affine input. -/
theorem radial_affine_native_rows_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {w : Amp} (hw : SmoothEnergy w) :
    ∀ᶠ z in 𝓝 (0 : ℝ), ∀ c q (n : ℕ), ContDiff ℝ n (radialAffineRow A t w c q z) := by
  obtain ⟨I,hI,_,hKI,_,_,_,d,_,ε,hε,hεd,_,_,hCongr,hMove⟩ := A.moves {t} isCompact_singleton
  have hti := hKI (mem_singleton t)
  have hSmall : ∀ᶠ z : ℝ in 𝓝 0, |z| * xNorm 6 w < ε :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 w < ε by simpa only [abs_zero,zero_mul] using hε)
  filter_upwards [hSmall] with z hz c q n
  let a := A.y t + z • w
  let f (s : ℝ) := A.flow t s a
  have hNear : admissible (A.y t) ε a := by
    refine ⟨fun m => x_add ((A.lift t).2.1 m) (x_smul z (hw m)),?_⟩
    dsimp only [a]
    rw [add_comm,add_sub_cancel_right,xNorm_smul z (hw 6)]
    exact hz
  obtain ⟨hStart,hSlab⟩ := (hMove t (mem_singleton t)).2.2.2.1 a hNear
  have hSolve := hCongr t hti _ _ (hSlab.2 t hti).1 ⟨hNear.1,hNear.2.trans_le hεd⟩ hStart
  rw [← slabNativeRow_eq_affine A t w z (f := f) hStart hSolve]
  exact radial_slab_native_row_smooth hI hSlab hti c q n

end QG.Scalar.Geometry.Dirichlet
