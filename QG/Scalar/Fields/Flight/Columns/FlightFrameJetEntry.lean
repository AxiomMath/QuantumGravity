import QG.Scalar.Fields.Flight.Columns.FlightFrameJetTotal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHessianValue
import QG.Scalar.Fields.Flight.Columns.FlightFrameRateL2
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionSup
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpatialRead

/-! The scalar position multipliers of the actual Hessian in both
free and auxiliary coordinates. For a value test every entry
has a physical rate factor and hence is uniformly in L². -/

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

def flightFrameJetEntry (c : Constants) (z : Space3 → Jet) (i j : Index) (x : Space3) : ℝ :=
  fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
    (flightFrameJetSlot c j) (flightFrameJetSlot c i)

def flightFrameLoad (c : Constants) (z : Space3 → Jet)
    (u : (Index) → FourierLp) (i : Index) : FourierLp :=
  ∑ j, flightFramePositionOp (fun x => (flightFrameJetEntry c z i j x:ℂ)) (u j)

private theorem value_jet (c : Constants) (i : AuxiliarySlot) :
    (flightFrameJetSlot c (.inr (.inr i,none))).2 = 0 := by
  rw [flightFrameJetSlot,flight_frame_aux_jet]
  funext j
  rcases j with ⟨k,r,s⟩ | ⟨r,s⟩ | ⟨⟩ | k | k | ⟨r,s⟩ <;>
    simp [DensityRates.entry,ratesOfJet]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flight_frame_jet_entries {c : Constants} (B : StationaryEnergy c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let z := fun t => flightFrameBase c (y t) (B.lift (y t))
      let z₀ := fun _ : Space3 => (flatValues.coords,(0:RateIndex → ℝ))
      (∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
        (flightFrameJetEntry c z₀ i j 0)) ∧
      ∀ {K : Set E}, IsCompact K → K ⊆ I →
        ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ u : (Index) → FourierLp, ∀ i : AuxiliarySlot,
          ∀ᵐ k ∂volume, ‖flightFrameLoad c (z t) u (.inr (.inr i,none)) k‖ ≤ C * ∑ j, ‖u j‖ := by
  have val (i : AuxiliarySlot) (j : Index) := flight_frame_hessian_value (E := E) B
    (flightFrameJetSlot c j) _ (value_jet c i)
  filter_upwards [flight_frame_hessian_coefficient (E := E) B,
    eventually_all.mpr (fun i => eventually_all.mpr (val i)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds B.positive)] with r hA hV hr
  intro I y hI hy hcoords z z₀
  have hCoeff (i j : Index) : FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c z₀ i j 0) := hA hI hy hcoords _ _
  refine ⟨hCoeff,?_⟩
  intro K hK hKI
  have hB (t : E) (ht : t ∈ I) : inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).1 2,(hy t ht).2.trans_lt hr⟩,(hy t ht).1⟩
  have hR := flight_frame_rate_l2 B hB hcoords hK hKI
  let row (i : AuxiliarySlot) : Index := .inr (.inr i,none)
  choose M hM hm using fun i j => hV i j hI hy hcoords hK hKI hR
  obtain ⟨D,hD,hP⟩ := flight_frame_position_sup
  let C := ∑ i, ∑ j, D * M i j
  have hn (i j) := mul_nonneg (zero_le_one.trans hD) (hM i j)
  refine ⟨C,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j,?_⟩
  intro t ht u i
  let p := flightFrameJetEntry c (z t) (row i)
  let w (j : Index) := flightFramePositionOp (fun x => (p j x:ℂ)) (u j)
  have h (j : Index) : ∀ᵐ k ∂volume, ‖w j k‖ ≤ C * ‖u j‖ := by
    obtain ⟨A,_,hp⟩ := (hCoeff (row i) j).multiplier hI hK hKI
    have hb (x) : ‖p j x‖ ≤ A := (Complex.norm_real _).symm.trans_le ((hp t ht).2.2.1 x)
    have hd : D * M i j ≤ C :=
      (Finset.single_le_sum (fun r _ => hn i r) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun s _ => hn r s))
          (Finset.mem_univ i))
    have h₁ : MemLp (p j) 2 volume := (hm i j t ht).1
    have h₂ : lpNorm (p j) 2 volume ≤ M i j := (hm i j t ht).2
    filter_upwards [hP (p := p j) (hp t ht).1.continuous.measurable ⟨A,hb⟩ h₁ (u j)] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hD)).trans hd) (norm_nonneg _))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ w,ae_all_iff.mpr h] with k he hk
  change ‖(∑ j, w j) k‖ ≤ _
  rw [he,Finset.sum_apply,Finset.mul_sum]
  exact norm_sum_le_of_le _ fun j _ => hk j

end QG.Scalar.Fields
