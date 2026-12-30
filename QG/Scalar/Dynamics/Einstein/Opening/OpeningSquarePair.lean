import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareEquality
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareForm
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareGraph
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareInverse
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareSpace

/-! `sp:II:qu:outer`, the two installed inverse products agree to six inverse powers on the
moving energy band with a small square cap. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "stage" => (fun k => W.stage (r k))
local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

/-- The spatial floor is independent of the energy, the square cap and
the placement of the first active subtraction. -/
theorem opening_square_pair (hδ : 0 < δ) (ha : 0 < a) (hW : TrialOnsets W) (g : Bump) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
    ∀ {s : Schedule} {first : ℕ} {T₀ Tg : Bool → ℕ → Op completedHilbert}
      {B : ℝ} {U₀ Ug : Auto},
    FromRows c s visible first stage Y.K (Y.A false) (nearTest c g space) T₀ 1 B U₀ →
    FromRows c s visible first stage Y.K (Y.A true) (nearTest c g space) Tg 1 B Ug →
    0 < B → (∀ t i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (Y.K i) (Y.A t i) (nearTest c g space) d) →
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8:ℝ),
      R ≤ (W.stage (32*d/c.mass):ℝ)^(-11/16:ℝ)/2 →
      ∀ {v : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d (1/4)) v = v →
        finiteCount (base c) ⌈d^3⌉₊ v → (Sq).P (Iic (R/4)) v = v →
        ‖U₀.symm v - Ug.symm v‖ ≤ 32 * (d^6)⁻¹ * ‖v‖ := by
  obtain ⟨space₀,hSpace⟩ := opening_square_space Y hW g
  refine ⟨space₀,?_⟩
  intro space hs s first T₀ Tg B U₀ Ug left right hB forms
  let near := nearTest c g space
  have pos := nearTest_position c g space first
  have read {t : Bool} {T : Bool → ℕ → Op completedHilbert} {V : Auto}
      (installed : FromRows c s visible first stage Y.K (Y.A t) near T 1 B V) :
      ∀ᶠ d : ℝ in atTop, ∀ i, NewtonColourRows c s visible first stage (Y.K i) near (T i) d := by
    apply eventually_all.mpr
    intro i
    filter_upwards [forms t i] with d h
    intro σ hσ M n v hv hE
    rw [newton_colour_read installed pos i hv]
    exact h σ hσ n v hv hE
  have hJ := (W.unbounded.comp radialDyad_tendsto).eventually_gt_atTop 0
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((hSpace space hs left).and (hJ.and
    (opening_square_match_interior Y hδ ha hW left right pos)))
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [opening_square_form Y left pos,read left,read right,
    opening_square_inverse c (C := 2*1) (by norm_num) hB,
    newton_colour_scale c first k one_pos] with d hForm hLeft hRight hInv hd
  intro R hR hTop
  refine hInv R hR left.ordered right.ordered hLeft hRight ?_
  intro i A hA hSub D F
  constructor
  · refine hForm R hR i ?_ hA hSub D
    intro j hj hMeet
    obtain ⟨w,hw,_,hTransfer,hPrice⟩ := (hk j (hd.2.2.2 j hj hMeet).1).1
    have hθ := Real.rpow_le_rpow hd.1.le
      (show d ≤ 16*(c.mass*r j) by linarith only [hMeet]) (by norm_num : (0:ℝ) ≤ 1/4)
    have hCost := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hθ (by norm_num : (0:ℝ) ≤ 24)) hw.le
    exact ⟨w,hw,hTransfer,hCost.trans (hPrice i).1,
      (mul_le_mul_of_nonneg_right hCost (norm_nonneg _)).trans (hPrice i).2⟩
  · refine opening_square_graph hd.1 hA hSub D F R ?_
    intro j hj hMeet Q n v hv hQ hSq
    obtain ⟨hLate,hCap⟩ := hd.2.2.2 j hj hMeet
    obtain ⟨⟨w,hw,hSmall,hTransfer,_⟩,hStage,hEq⟩ := hk j hLate
    have hj' : first ≤ j := (Finset.mem_Ico.mp hj).1
    have hPos : (0:ℝ) < W.stage (r j) := by exact_mod_cast hStage
    have hMax : r j ≤ 32*d/c.mass :=
      (le_div_iff₀ hMass).mpr (by linarith only [hCap])
    have hLe := hTop.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hPos (Nat.cast_le.mpr (W.increasing hMax)) (by norm_num))
      (by norm_num))
    refine hEq hj' hw hSmall hTransfer i n v hv hQ ?_
    have h := outer_projection_of_subset (Sq) measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr hLe) v
    rwa [hSq] at h

end QG.Scalar.Dynamics.Einstein
