import QG.Scalar.Integration.Shapes.RegisteredShapePlaced
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColumnActions

/-! The sign and the rest-frame rotation of a raw polygon column follow
from its coefficient equation on the original chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical BigOperators

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open QG.Scalar.Microscopic.PhysicalPolygonRead (OrderedCoordinates IsOccupied orderedWave coordinatesOnly
  ordered_sampling chart_factor_pos chart_pull_ae orderedMomentumEq_of_rows)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ReadsTT ScalarClockBand)
open QG.Scalar.Binding
open QG.Scalar.Binding.BindingSourceRotation (wave_boost_rest spinMix spinWeight)
open private column_occupied column_ordered from QG.Scalar.Integration.Shapes.RegisteredShapePlaced
open private coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private carrierSign weight_insert wave_signResidual from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
open private rotateIndex rotateIndex_coordinates from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColumnActions
open private ChartRotation physicalChart_rotation rotRow inverseRotation rotRow_inverse
  inverseRotation_inverse rotRow_preserving occupied_rotate supported_rotate shell_inverse
  insert_rotate factor_rotate profile_rotate ttWeight spinMix_insert placed_sum
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

/-- The scalar sign equation on both parity branches of the raw chart. -/
def CoefficientSign (A : Chart s μ shape) (U U' : Lp x.H.E 2 (polygonMeasure μ)) : Prop :=
  ∀ᵐ q ∂polygonMeasure μ,
    U' q = carrierSign (A.oddShape q.2.2.2) • x.θ.boundary.symmetry.sign (U q)

/-- The raw coefficient equation for a rest rotation pulls back the frame
and total momentum while leaving the energy and shape fixed. -/
def CoefficientRotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (U U' : Lp x.H.E 2 (polygonMeasure μ)) : Prop :=
  ∀ᵐ q ∂polygonMeasure μ,
    U' q = x.F.boost L (U (rotateIndex (inverseRotation (QG.Scalar.Binding.vacancyLorentzRotation L hL)) q))

variable [IsProbabilityMeasure μ] {z : ScalarModel.BH.IdleLaw.Slot}
    {U U' : Lp x.H.E 2 (polygonMeasure μ)} {v v' : x.H.E}

/-- Scalar sign on the raw slot, including the sign of the optional
carrier scalar. -/
theorem Column.sign (h : Column x A z U v) (h' : Column x A z U' v')
    (_uniform : uniformFrames μ) (C : OrderedCoordinates (x := x) A)
    (hTT : ReadsTT A) (hBand : ScalarClockBand A)
    (hC : CoefficientSign A U U') : x.θ.boundary.symmetry.sign v = v' := by
  let S := x.θ.boundary.symmetry.sign
  have hOcc : IsOccupied A (S v) := by
    intro n
    filter_upwards [(column_occupied h) n, RowSign.wave_sign x.θ.boundary.symmetry n v] with k hk hs σ hn
    exact hk σ (fun hz => hn (by rw [hs σ, hz, mul_zero]))
  apply C.determines _ _ hOcc (column_occupied h')
  apply orderedMomentumEq_of_rows A
  intro odd
  have hWave (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
      (RowSign.wave_sign x.θ.boundary.symmetry (16 + scalarCount odd + n) v))
  have hWave := chart_pull_ae A (C.jacobianMeasurable odd) (ae_all_iff.mpr hWave)
  have hv := ae_all_iff.mpr (column_ordered h C.jacobianMeasurable hTT hBand odd)
  have hv' := ae_all_iff.mpr (column_ordered h' C.jacobianMeasurable hTT hBand odd)
  filter_upwards [hv, hv', hWave, (coordinates_qmp odd).ae hC]
    with a hv hv' hw hC ha n
  have hC' : U' (coordinatesOnly a) =
      carrierSign odd • S (U (coordinatesOnly a)) := by
    have ho := (A.regular odd a ha).2.2.2.1
    change U' (coordinatesOnly a) =
      carrierSign (A.oddShape a.shape) • S (U (coordinatesOnly a)) at hC
    rwa [ho] at hC
  filter_upwards [hv n ha, hv' n ha, hw ha n,
    wave_signResidual odd (U (coordinatesOnly a)) n]
    with k hv hv' hw hr σ τ
  apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A ha n).ne'
  have hs := hw (insertSpins odd τ σ)
  change orderedWave odd n (S v) (A.momenta a) k σ τ =
    RowSign.weight (insertSpins odd τ σ) * orderedWave odd n v (A.momenta a) k σ τ at hs
  change A.factor c odd n a • orderedWave odd n (S v) (A.momenta a) k σ τ =
    A.factor c odd n a • orderedWave odd n v' (A.momenta a) k σ τ
  rw [hs, weight_insert, hv' σ τ, hC', hr σ]
  have h := hv σ τ
  simp only [Complex.real_smul] at h ⊢
  rw [mul_left_comm, h]
  split <;> simp_all only [zero_mul, mul_assoc, mul_left_comm, mul_comm]

/-- A rest rotation acts on the raw slot with the same arm as the original
coefficient, since the shape is unchanged. -/
theorem Column.rotation (h : Column x A z U v) (h' : Column x A z U' v')
    (hμ : uniformFrames μ) (C : OrderedCoordinates (x := x) A)
    (hTT : ReadsTT A) (hBand : ScalarClockBand A) (D : ChartRotation A)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (hC : CoefficientRotation L hL U U') :
    x.F.boost L v = v' := by
  let R := vacancyLorentzRotation L hL
  let I := inverseRotation R
  let S := x.F.boost L
  have hOcc : IsOccupied A (S v) :=
    supported_rotate L hL (column_occupied h) (fun _ _ _ _ hm ho => occupied_rotate D R hm ho)
  apply C.determines _ _ hOcc (column_occupied h')
  apply orderedMomentumEq_of_rows A
  intro odd
  let mp := (rotRow_preserving R hμ odd).quasiMeasurePreserving
  have hw (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
      (wave_boost_rest x.F L hL (16 + scalarCount odd + n) v))
  have hw := mp.ae (chart_pull_ae A (C.jacobianMeasurable odd) (ae_all_iff.mpr hw))
  have hv := ae_all_iff.mpr (column_ordered h C.jacobianMeasurable hTT hBand odd)
  have hv' := ae_all_iff.mpr (column_ordered h' C.jacobianMeasurable hTT hBand odd)
  have hRows : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        orderedWave odd n (S v) (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ =
        orderedWave odd n v' (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ := by
    filter_upwards [hv, mp.ae hv', hw,
      mp.ae ((coordinates_qmp odd).ae hC)] with a hv hv' hw hC ha n
    have hRa := ChartRotation.domain D R odd a ha
    have hC' : U' (coordinatesOnly (rotRow R a)) =
        S (U (coordinatesOnly a)) := by
      change _ = S (U (rotateIndex I (coordinatesOnly (rotRow R a)))) at hC
      rwa [rotateIndex_coordinates, rotRow_inverse] at hC
    let mk := (vacancyShellIsometry_measurePreserving R.val n).quasiMeasurePreserving
    have hr := mk.ae (wave_boost_rest x.F L hL n (U (coordinatesOnly a)))
    filter_upwards [hv n ha, mk.ae (hv' n hRa), mk.ae (hw hRa n), hr]
      with k hv hv' hw hr σ τ
    have hh := hw (insertSpins odd τ σ)
    change orderedWave odd n (S v) (A.momenta (rotRow R a))
      (vacancyShellIsometry R.val n k) σ τ =
      spinMix R.val (x.F.wave (16 + scalarCount odd + n) v
        (vacancyShellIsometry R.val.symm _ (insertMomenta c odd (A.momenta (rotRow R a))
          (vacancyShellIsometry R.val n k)))) (insertSpins odd τ σ) at hh
    rw [insert_rotate D R ha, shell_inverse] at hh
    have hr' := hr σ
    change x.F.wave n (S (U (coordinatesOnly a)))
      (vacancyShellIsometry R.val n k) σ =
      spinMix R.val (x.F.wave n (U (coordinatesOnly a))
        (vacancyShellIsometry R.val.symm n (vacancyShellIsometry R.val n k))) σ at hr'
    rw [shell_inverse] at hr'
    apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A hRa n).ne'
    change A.factor c odd n (rotRow R a) •
      orderedWave odd n (S v) (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ =
      A.factor c odd n (rotRow R a) •
        orderedWave odd n v' (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) σ τ
    rw [hh, hv' σ τ, factor_rotate D R ha, spinMix_insert, hC', hr']
    by_cases hArm : A.armAt a.shape = arm z
    · have hArm' : A.armAt (rotRow R a).shape = arm z := hArm
      simp only [ite_eq_left hArm, Complex.real_smul] at hv
      simp only [ite_eq_left hArm', Complex.real_smul]
      rw [profile_rotate D R ha]
      have ht (η : Fin 16 → Axis × Axis) (ρ : Spins n) :
          (A.factor c odd n a : ℂ) * x.F.wave (16 + scalarCount odd + n) v
            (insertMomenta c odd (A.momenta a) k) (insertSpins odd η ρ) =
          (A.profile odd a η : ℂ) * (1 * x.F.wave n
            (U (coordinatesOnly a)) k ρ) := by
        simpa only [one_mul, orderedWave] using hv ρ η
      simpa only [one_mul, spinMix] using
        (placed_sum _ 1 _ (ttWeight R τ) (spinWeight R.val σ) _ _ ht)
    · have hArm' : A.armAt (rotRow R a).shape ≠ arm z := hArm
      simp only [ite_eq_right hArm] at hv
      simp only [ite_eq_right hArm', Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun ρ _ => ?_
      rw [mul_left_comm]
      have hh : (A.factor c odd n a : ℂ) * x.F.wave (16 + scalarCount odd + n) v
          (insertMomenta c odd (A.momenta a) k) (insertSpins odd η ρ) = 0 := hv ρ η
      rw [hh, mul_zero]
  have hRows := (rotRow_preserving I hμ odd).quasiMeasurePreserving.ae hRows
  have hback (a : Row) : rotRow R (rotRow I a) = a := by
    simpa only [I, inverseRotation_inverse] using rotRow_inverse I a
  filter_upwards [hRows] with a hrows ha n
  have hk := (vacancyShellIsometry_measurePreserving R.val.symm n).quasiMeasurePreserving.ae
    (hrows (ChartRotation.domain D I _ _ ha) n)
  have hi (k : Shell n) : vacancyShellIsometry R.val n (vacancyShellIsometry R.val.symm n k) = k :=
    shell_inverse R.val.symm k
  simpa only [hback, hi] using hk

/-- For a physical carrier chart the required rotation law is supplied by
its rounded domain and solved scale. -/
theorem Column.rotation_of_physicalChart {ι : Type} [Countable ι]
    (P : QG.Scalar.Microscopic.PhysicalPolygonArmPatches.Allocation ι QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch) (j : ι)
    (hw : QG.Scalar.Microscopic.PhysicalPolygonRows.Windows s) (hμ : uniformFrames μ)
    (h : Column x (QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart P j hw hμ) z U v)
    (h' : Column x (QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart P j hw hμ) z U' v')
    (C : OrderedCoordinates (x := x) (QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart P j hw hμ))
    (hTT : ReadsTT (QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart P j hw hμ))
    (hBand : ScalarClockBand (QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart P j hw hμ))
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (hC : CoefficientRotation L hL U U') :
    x.F.boost L v = v' :=
  h.rotation h' hμ C hTT hBand (physicalChart_rotation P j hw hμ) L hL hC

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
