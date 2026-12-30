import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterApart
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment

/-! The physical assembly with the full outer-band travelling factor. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOuterAssembly

open MovingFillingFamilies
open MovingBlockSymmetrization (attachOccupationsLinear attachOccupations movingBands_disjoint
  attachOccupations_norm)
open OccupiedOuterRead (Sections raw raw_curry raw_mass coefficient coefficient_norm admissible)
open OccupiedOuterActions (project project_mem project_fix)
open OccupiedOuterCut (InBand curry_mem)
open MovingCellSections (curry)

set_option maxHeartbeats 1300000

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    {R : ℝ} (h10 : 10 ≤ a.val.scaleIndex)
    (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)

local notation "E" => Sections x.H (N (rowCell a))
local notation "base" => (volume : Measure (ℝ × Space3))
local notation "P" => project x R (N (rowCell a))
local notation "read" => coefficient (first := first) x F a hN hmargin
local notation "g" => raw (first := first) x F a hN hmargin
local notation "hb" => movingBands_disjoint c a.val.scale
local notation "valid" => admissible (first := first) x F a hN hmargin h10 hlow

private def linear : E →ₗ[ℂ] x.H.E :=
  attachOccupationsLinear x.F hb ((g).comp (P).toLinearMap)
    (fun u => valid (P u) (project_mem x R u))

local notation "L" => linear (first := first) x F a hN hmargin h10 hlow

private theorem linear_norm (u : E) : ‖L u‖ = ‖read (P u)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (attachOccupations_norm x.F hb (valid (P u) (project_mem x R u))).trans
    (raw_mass (first := first) x F a hN hmargin (P u)).tsum_eq

/-- Extend the fixed physical hard and filling attachment before any
screen on the travelling energy, recoil or number is applied. -/
def lift : E →L[ℂ] x.H.E :=
  (L).mkContinuous ‖(read).comp P‖ fun u => by
    rw [linear_norm]
    exact ((read).comp P).le_opNorm u

local notation "J" => lift (first := first) x F a hN hmargin h10 hlow

theorem lift_eq {u : E} (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) :
    J u = attachOccupations x.F hb (valid u hu) := by
  have e := project_fix x R hu
  change attachOccupations x.F hb (valid (P u) (project_mem x R u)) = _
  congr 1
  exact congrArg g e

theorem onCell (u : E) : OccupiedOuterApart.OnCell F a x R (J u) :=
  OccupiedOuterApart.attach_onCell F a hlow (g (P u))
    (OccupiedOuterRead.support (first := first) x F a hN hmargin h10 hlow (P u)
      (project_mem x R u)) x (valid (P u) (project_mem x R u))

theorem lift_norm {u : E} (hu : P u = u)
    (hd : ∀ᵐ z ∂base, ¬a.val.fibreDomain first z.1 z.2 → u z = 0) :
    ‖J u‖ = ‖u‖ := by
  change ‖L u‖ = _
  rw [linear_norm, hu, coefficient_norm (first := first) x F a hN hmargin u hd]

theorem lift_inner {u v : E} (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i))
    (hv : ∀ᵐ z ∂base, ∀ i, InBand x R (v z i))
    (hdu : ∀ᵐ z ∂base, ¬a.val.fibreDomain first z.1 z.2 → u z = 0)
    (hdv : ∀ᵐ z ∂base, ¬a.val.fibreDomain first z.1 z.2 → v z = 0) :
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
    simpa only [neg_smul, sub_eq_add_neg] using hsum (-t)
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J u) (J v),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u v]
  simp only [← map_smul, ← map_add, ← map_sub, hsum, hsub, hplus, hminus]

/-- The extension agrees with the original physical attachment on every
screened moving-cell section. -/
theorem lift_curry (hband : ∀ h, r a.val.dyad * h ∈ plateau (r a.val.dyad) 16 → outerBand R h)
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    J (curry x v) = MovingPhysicalAttachment.attach x F a hN hmargin ho v := by
  rw [lift_eq x F a hN hmargin h10 hlow (curry_mem x R hband v)]
  change _ = attachOccupations x.F hb (MovingPhysicalAttachment.admissible
    (first := first) x F a hN hmargin ho v)
  congr 1
  exact raw_curry x F a hN hmargin v

end QG.Scalar.Binding.OccupiedOuterAssembly
