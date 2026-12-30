import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOuterRead
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOuterGenerator
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingExtension
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentAssembly
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentMotion

/-! Displacement on the entire travelling band of a marked row. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PrivateOuterMotion

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base)
open MovingCellInternal (split Allowed basis)
open MovingCellSections (curry)
open MovingBlockSymmetrization (attachOccupationsLinear attachOccupations movingBands_disjoint
  attachOccupations_norm)
open PrivateSchedule (Schedule digits)
open PrivateOuterRead (admissible coefficients)
open PrivateOuterGenerator (profile profile_support profile_vanishes raw_product)
open PrivateMovingBridge (orderedRead)
open OccupiedOuterRead (Sections)
open OccupiedOuterActions (act project act_indicator project_mem project_fix act_weyl)
open OccupiedOuterCut (InBand curry_mem)
open OccupiedCoherentBlocks (residual)
open private components_mass from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge

set_option maxHeartbeats 1100000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)
    {R : ℝ} (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)

local notation "M" => digits S m
local notation "E" => Sections x.H M
local notation "base" => (volume : Measure Base)
local notation "P" => project x R M
local notation "read" => orderedRead S hm a
local notation "hb" => movingBands_disjoint c a.val.scale
local notation "valid" => admissible S hm a hlow

private def linear : E →ₗ[ℂ] x.H.E :=
  attachOccupationsLinear x.F hb ((coefficients S hm a).comp (P).toLinearMap)
    (fun u => valid (P u) (project_mem x R u))

local notation "L" => linear S hm a hlow

private theorem linear_norm (u : E) : ‖L u‖ = ‖read (P u)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (attachOccupations_norm x.F hb (valid (P u) (project_mem x R u))).trans
    (components_mass a.val (read (P u))).tsum_eq

/-- Take the travelling projection without imposing the narrower
admission cuts on total recoil, energy and number. -/
def lift : E →L[ℂ] x.H.E :=
  (L).mkContinuous ‖(read).comp P‖ fun u => by
    rw [linear_norm]
    exact ((read).comp P).le_opNorm u

local notation "J" => lift S hm a hlow

theorem lift_eq {u : E} (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) :
    J u = attachOccupations x.F hb (valid u hu) := by
  change attachOccupations x.F hb (valid (P u) (project_mem x R u)) = _
  congr 1
  exact congrArg (coefficients S hm a) (project_fix x R hu)

theorem onCell (u : E) : PrivateOuterApart.OnCell x a.val (J u) :=
  PrivateOuterRead.onCell S hm a hlow (P u) (project_mem x R u)

private theorem lift_norm {u : E} (hu : P u = u)
    (hd : ∀ᵐ z ∂base, ¬a.val.fibreDomain S.first z.1 z.2 → u z = 0) :
    ‖J u‖ = ‖u‖ := by
  change ‖L u‖ = _
  rw [linear_norm, hu, PrivateOuterRead.norm S hm a u hd]

theorem lift_inner {u v : E} (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i))
    (hv : ∀ᵐ z ∂base, ∀ i, InBand x R (v z i))
    (hdu : ∀ᵐ z ∂base, ¬a.val.fibreDomain S.first z.1 z.2 → u z = 0)
    (hdv : ∀ᵐ z ∂base, ¬a.val.fibreDomain S.first z.1 z.2 → v z = 0) :
    ⟪J u, J v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hsum (t : ℂ) : ‖J (u + t • v)‖ = ‖u + t • v‖ := by
    apply lift_norm
    · rw [map_add, map_smul, project_fix x R hu, project_fix x R hv]
    filter_upwards [hdu, hdv, Lp.coeFn_add u (t • v), Lp.coeFn_smul t v] with z hz hz' he he' h
    rw [he, Pi.add_apply, he', Pi.smul_apply, hz h, hz' h, smul_zero, add_zero]
  have hplus : ‖J (u + v)‖ = ‖u + v‖ := by simpa only [one_smul] using hsum 1
  have hminus : ‖J (u - v)‖ = ‖u - v‖ := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using hsum (-1)
  have hsub (t : ℂ) : ‖J (u - t • v)‖ = ‖u - t • v‖ := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using hsum (-t)
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J u) (J v),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u v]
  simp only [← map_smul, ← map_add, ← map_sub, hsum, hsub, hplus, hminus]

theorem lift_curry (hband : ∀ h, r a.val.dyad * h ∈ plateau (r a.val.dyad) 16 → outerBand R h)
    (v : MovingCellCoefficients.State a.val c S.first M) :
    J (curry x v) = PrivateMovingAttachment.attach S hm a v := by
  rw [lift_eq S hm a hlow (curry_mem x R hband v)]
  rfl

local notation "I[" t ", " i ", " hs ", " hν "]" =>
  indicatorConstLp 2 hs hν (Split.pair (split x.H M) t (basis M i))
private abbrev degree : ℕ := (PrivateMovingCell.layout S hm a).n + (PrivateMovingCell.layout S hm a).l + 3

private theorem on_indicator {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞)
    (t : x.H.E) (i : Allowed M)
    (hu : ∀ᵐ z ∂base, ∀ k, InBand x R (I[t,i,hs,hν] z k))
    (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, J I[t,i,hs,hν]⟫_ℂ =
      ⟪x.F.expVec f, t⟫_ℂ * residual f (profile S hm a s i (degree S hm a)) := by
  rw [lift_eq S hm a hlow hu]
  exact OccupiedCoherentAssembly.inner_attachOccupations x.F hb _ t
    (profile S hm a s i) (profile_vanishes S hm a s i)
    (raw_product S hm a t i hs hν) f hf

variable {g : Amp} (hg : Amplitude g)
    (hsupp : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)

local notation "D" => unitaryOp (x.F.D g)
local notation "A" => act M D

include hg hsupp

private theorem displace_indicator {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞)
    (t : x.H.E) (i : Allowed M) :
    D (J (P I[t,i,hs,hν])) = J (A (P I[t,i,hs,hν])) := by
  have hu := project_mem x R I[t,i,hs,hν]
  have hv := act_weyl x R hg hsupp hu
  unfold project at hu hv ⊢
  rw [act_indicator] at hu hv ⊢
  rw [act_indicator] at hv ⊢
  let t' := OccupiedOuterCut.cut x R t
  refine OccupiedCoherentMotion.movingProduct x g hg hsupp (profile S hm a s i (degree S hm a)) ?_
    (on_indicator S hm a hlow hs hν t' i hu)
    (on_indicator S hm a hlow hs hν (D t') i hv)
  intro q r hn
  obtain ⟨hh,hf,_⟩ := profile_support S hm a s i _ q r hn
  exact ⟨fun j hj => hh j (hlow _ hj), fun j hj => hf j (hlow _ hj)⟩

/-- Displace the entire band before reimposing the row projector. -/
theorem displace (u : E) (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) :
    x.F.D g (J u) = J (A u) := by
  have h : ((D).comp J).comp P = ((J).comp A).comp P := by
    apply PrivateMovingExtension.ext S a
    rintro ⟨_,⟨t,i⟩,rfl⟩ s hs hν
    exact displace_indicator S hm a hlow hg hsupp hs hν t i
  have he : D (J (P u)) = J (A (P u)) := DFunLike.congr_fun h u
  rwa [project_fix x R hu] at he

end QG.Scalar.Binding.PrivateOuterMotion
