import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneProfile

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

open Boson.TensorTests

local notation "Entries" => Component → ℝ
local notation "Rate" => (Index) → ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem flight_frame_profile_jet (c : Constants) (ψ : ℝ) (k : Space3) (s : Bool)
    (u : Entries) :
    let Q := flightFrameTensor u
    let ε := flightFramePolarity s
    let D := flightFramePlaneMode c ψ k Q ((-ε) • Q) (u sc) (-ε * u sc)
    flightFrameJetSum c (flightFramePlaneProfile ψ k s u) = (0,D.entry) := by
  intro Q ε D
  let p : Entries := fun i => flightFramePlaneProfile ψ k s u (.inl i)
  let d : Axis → Entries := fun r i => flightFramePlaneProfile ψ k s u (.inr (.inl i,some r))
  have hExpand : ((0 : Entries), p, d) = ∑ i : Component,
      (p i • ((0, Pi.single i 1, 0) : Entries × Entries × (Axis → Entries)) +
        ∑ r : Axis, d r i • (0, 0, Pi.single r (Pi.single i 1))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero]
    · simpa only [Prod.snd_sum, Prod.fst_sum, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
        Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero] using pi_single_expand p
    · funext r i
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite, -Fintype.sum_sum_type]
  have hSum : flightFrameJetSum c (flightFramePlaneProfile ψ k s u) =
      flightFrameFreeJet c (0, p, d) := by
    rw [hExpand]
    simp only [flightFrameJetSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
      flightFramePlaneProfile, flightFrameJetSlot, zero_smul, Finset.sum_const_zero,
      zero_add, add_zero, map_sum, map_add, map_smul, Finset.sum_add_distrib, p, d]
  rw [hSum, flight_frame_free_jet]
  apply Prod.ext
  · (simp [DensityValues.coords, Matrix.of]; rfl)
  · funext q
    rcases q with (⟨r,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩) <;>
      simp [D, Q, ε, p, d, flightFramePlaneMode, flightFramePlaneFree, DensityRates.entry,
        flightFramePlaneProfile, flightFrameQScale, flightFrameTensor, tt, sc, div_eq_mul_inv] <;>
      ring

theorem flight_frame_profile_aux (c : Constants) (k : Space3) (a : AuxiliarySlot → ℝ) :
    flightFrameJetSum c (flightFrameAuxProfile k a) =
      (0,(flightFramePlaneAux (fun i => k i) a).entry) := by
  let v : AuxiliaryJetSpace := Sum.elim (fun _ => 0) (fun p => k p.2 * a p.1)
  have hSum : flightFrameJetSum c (flightFrameAuxProfile k a) = flightFrameAuxJet v := by
    conv_rhs => rw [pi_single_expand v]
    simp only [flightFrameJetSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
      flightFrameAuxProfile, flightFrameJetSlot, zero_smul, Finset.sum_const_zero,
      zero_add, map_sum, map_add, map_smul, v, Sum.elim_inl, Sum.elim_inr]
  rw [hSum, flight_frame_aux_jet]
  apply Prod.ext
  · (simp [v, valuesOfJet, DensityValues.coords, Matrix.of]; rfl)
  · rfl

end QG.Scalar.Fields
