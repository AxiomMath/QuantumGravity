import QG.Scalar.Fields.Peierls.WaitGaugeCoordinateCoupling
import QG.Scalar.Fields.Slices.ADMScalarLowerCompact

/-! The homogeneous gauge-wave coupling in the ADM wave slots. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel

private abbrev GaugeSlots := (Index × ADMWaveSlot) → ℝ

private def framedSpatialDerivative (R : Mat3) (a : Index) (j : Axis) : GaugeSlots →ₗ[ℝ] ℝ :=
  ∑ k, R⁻¹ j k • LinearMap.proj (a,some (some k))

/-- Recover the gauge value and all four coordinate derivatives from the
normal derivative and the framed spatial gradient. -/
def gaugeFramedCoordinateJet (R : Mat3) (N : ℝ) (V : Axis → ℝ) :
    GaugeSlots →ₗ[ℝ] GaugeCoordinateJet :=
  LinearMap.pi fun slot =>
    match slot.2 with
    | none => LinearMap.proj (slot.1,none)
    | some i => Fin.cases
        (N • LinearMap.proj (slot.1,some none) + ∑ j, V j • framedSpatialDerivative R slot.1 j)
        (framedSpatialDerivative R slot.1) i

/-- The frame reconstruction gives the actual coordinate jet of a scalar block. -/
theorem gaugeFramedCoordinateJet_state {R : Mat3} (hR : IsUnit R.det)
    {N : Function4} {V : Four → Axis → ℝ} (u : Index → Function4) (p : Four) (hN : N p ≠ 0) :
    gaugeFramedCoordinateJet R (N p) (V p)
      (fun slot => admFrameState R (admScalarWaveState N V (u slot.1) p) slot.2) = gaugeCoordinateJet u p := by
  let z (slot : Index × ADMWaveSlot) := admFrameState R (admScalarWaveState N V (u slot.1) p) slot.2
  have hgrad (a : Index) (j : Axis) : framedSpatialDerivative R a j z = d4 (u a) j.succ p := by
    have h := congrArg (fun U : ADMFirstOrderState => U.2.1 j) (admUnframeState_frame hR (admScalarWaveState N V (u a) p))
    simpa only [framedSpatialDerivative, z, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, admUnframeState, Matrix.mulVec, dotProduct, admScalarWaveState] using h
  change gaugeFramedCoordinateJet R (N p) (V p) z = gaugeCoordinateJet u p
  funext slot
  rcases slot with ⟨a, _ | i⟩
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [gaugeFramedCoordinateJet, LinearMap.pi_apply, Fin.cases_zero, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.sum_apply, smul_eq_mul,
        hgrad, gaugeCoordinateJet]
      change N p * admUnitNormalD N V (u a) p +
        (∑ j, V p j * d4 (u a) j.succ p) = d4 (u a) 0 p
      simp only [admUnitNormalD, admNormalD]
      field_simp
      ring
    · exact hgrad a j

/-- Smooth framed fields produce a smooth coordinate first jet pointwise. -/
theorem gaugeFramedCoordinateJet_smooth {S : Set Four} {R : Four → Mat3}
    {N : Function4} {V : Four → Axis → ℝ} {z : Four → GaugeSlots}
    (hR : ∀ j k, ContDiffOn ℝ ∞ (fun p => (R p)⁻¹ j k) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hz : ∀ slot, ContDiffOn ℝ ∞ (fun p => z p slot) S) (slot : Index × Option Index) :
    ContDiffOn ℝ ∞ (fun p => gaugeFramedCoordinateJet (R p) (N p) (V p) (z p) slot) S := by
  have hgrad (a : Index) (j : Axis) : ContDiffOn ℝ ∞ (fun p => framedSpatialDerivative (R p) a j (z p)) S := by
    simp only [framedSpatialDerivative, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact ContDiffOn.sum fun k _ => (hR j k).mul (hz (a,some (some k)))
  rcases slot with ⟨a, _ | i⟩
  · exact hz (a,none)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [gaugeFramedCoordinateJet, LinearMap.pi_apply, Fin.cases_zero,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        LinearMap.sum_apply, smul_eq_mul]
      exact (hN.mul (hz (a,some none))).add (ContDiffOn.sum fun j _ => (hV j).mul (hgrad a j))
    · exact hgrad a j

private theorem linearMap_apply_sum_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (z : ι → ℝ) : L z = ∑ i, L (Pi.single i 1) * z i := by
  have h : z = ∑ i, z i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    L z = L (∑ i, z i • Pi.single i 1) := congrArg L h
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The matrix added to the scalar ADM blocks of the gauge covector system. -/
def gaugeFramedCoupling (γ : ℝ) (g : Metric4) (φ : Function4) (R : Four → Mat3)
    (N : Function4) (V : Four → Axis → ℝ) (row col : Index × ADMWaveSlot) (p : Four) : ℝ :=
  admFrameForcing (N p) (gaugeCoordinateForce γ g φ p row.1
    (gaugeFramedCoordinateJet (R p) (N p) (V p) (Pi.single col 1))) row.2

/-- Evaluating the matrix is the ADM normal-slot insertion of the wave force. -/
theorem gaugeFramedCoupling_eval (γ : ℝ) (g : Metric4) (φ : Function4) (R : Four → Mat3)
    (N : Function4) (V : Four → Axis → ℝ) (p : Four) (k : Index) (z : GaugeSlots) :
    (fun j => ∑ l, gaugeFramedCoupling γ g φ R N V (k,j) l p * z l) =
      admFrameForcing (N p) (gaugeCoordinateForce γ g φ p k
        (gaugeFramedCoordinateJet (R p) (N p) (V p) z)) := by
  let L := (gaugeCoordinateForce γ g φ p k).comp (gaugeFramedCoordinateJet (R p) (N p) (V p))
  funext j
  rcases j with _ | (_ | j)
  · simp [gaugeFramedCoupling, admFrameForcing]
  · change (∑ l, (-N p * L (Pi.single l 1)) * z l) = -N p * L z
    rw [linearMap_apply_sum_coordinates L z, Finset.mul_sum]
    simp only [mul_assoc]
  · simp [gaugeFramedCoupling, admFrameForcing]

/-- Smoothness of every coupling entry on an open regular coordinate region. -/
theorem gaugeFramedCoupling_smooth {g : Metric4} {φ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hdet : ∀ p ∈ S, (g p).det ≠ 0)
    {R : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    (hR : ∀ j k, ContDiffOn ℝ ∞ (fun p => (R p)⁻¹ j k) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (γ : ℝ) (row col : Index × ADMWaveSlot) : ContDiffOn ℝ ∞ (gaugeFramedCoupling γ g φ R N V row col) S := by
  have hF (k : Index) := gaugeCoordinateForce_smooth hS hg hφ hdet γ
    (z := fun p => gaugeFramedCoordinateJet (R p) (N p) (V p) (Pi.single col 1))
    (gaugeFramedCoordinateJet_smooth hR hN hV (fun _ => contDiffOn_const)) k
  rcases row with ⟨k, _ | (_ | j)⟩
  · exact contDiffOn_const
  · exact hN.neg.mul (hF k)
  · exact contDiffOn_const

end QG.Scalar.Fields
