import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReindex
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScreen
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourier

/-! Masked and screened Fourier sections of the original release placement. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedSection

open OccupiedFourier (Carrier JointMeasure mask mask_ae_dyad)
open OccupiedScreen (screen screen_ae screen_norm_le screen_idempotent)
open OccupiedReindex (reindex reindex_ae reorder_measurePreserving)

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)

local notation "labels" => (Placement.labelMeasure (I.released.placement (r j)))
local notation "residual" => (Placement.residual (I.released.placement (r j)))
local notation "baseMeasure" => (volume : Measure (ℝ × Space3))
local notation "fibreMeasure" => (Measure.prod labels (volume : Measure ℝ))

variable [hLabels : SFinite (I.released.placement (r j)).labelMeasure] (a : Cell) (b : ℝ)

include hLabels

/-- Take the cell mask and the travelling screen before reading Bochner sections. -/
def sectionMap : Carrier I j →L[ℂ] Lp (Lp x.H.E 2 fibreMeasure) 2 baseMeasure :=
  (reindex labels x.H a b).toContinuousLinearMap.comp
    ((screen x residual a labels).comp (mask I j a))

theorem section_norm_le (u : Carrier I j) : ‖sectionMap I j a b u‖ ≤ ‖mask I j a u‖ := by
  change ‖reindex labels x.H a b (screen x residual a labels (mask I j a u))‖ ≤ _
  rw [LinearIsometry.norm_map]
  simpa only [one_mul] using
    (screen x residual a labels).le_of_opNorm_le (screen_norm_le x residual a labels) (mask I j a u)

/-- The joint cell event, travelling cut and signed phase depend on the other cell fields. -/
theorem section_parity (parity : Bool) : sectionMap I j {a with parity := parity} b =
    sectionMap I j a b := by
  rfl

private theorem ae_sections {P : JointIndex → Prop} (h : ∀ᵐ p ∂JointMeasure I j, P p) :
    ∀ᵐ z : ℝ × Space3 ∂baseMeasure, ∀ᵐ e : Front.Fine × ℝ ∂fibreMeasure,
      P (e.1, z.1, e.2, z.2) :=
  Measure.ae_ae_of_ae_prod ((reorder_measurePreserving labels).quasiMeasurePreserving.ae h)

/-- Each section is fixed by the travelling projection lifted through the residual right leg. -/
theorem section_fixed (u : Carrier I j) :
    ∀ᵐ z : ℝ × Space3 ∂baseMeasure,
      ((residual).right.pull (OccupiedTravel.cut x a z.1 z.2)).compLpL 2 fibreMeasure
        (sectionMap I j a b u z) = sectionMap I j a b u z := by
  let v := screen x residual a labels (mask I j a u)
  have hv : ∀ᵐ p : JointIndex ∂JointMeasure I j,
      (residual).right.pull (OccupiedTravel.cut x a p.2.1 p.2.2.2) (v p) = v p := by
    have h := screen_ae x residual a labels v
    rw [show screen x residual a labels v = v from
      screen_idempotent x residual a labels (mask I j a u)] at h
    exact h.symm
  filter_upwards [reindex_ae labels x.H a b v, ae_sections I j hv] with z hval hfix
  let P := (residual).right.pull (OccupiedTravel.cut x a z.1 z.2)
  apply Lp.ext
  filter_upwards [P.coeFn_compLpL (sectionMap I j a b u z), hval, hfix] with e he hval hfix
  change (P.compLpL 2 fibreMeasure (sectionMap I j a b u z)) e = P (sectionMap I j a b u z e) at he
  change a.phase b z.1 • sectionMap I j a b u z e = v (e.1, z.1, e.2, z.2) at hval
  change P (v (e.1, z.1, e.2, z.2)) = v (e.1, z.1, e.2, z.2) at hfix
  rw [he]
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • P (sectionMap I j a b u z e) = a.phase b z.1 • sectionMap I j a b u z e
  rw [← P.map_smul, hval, hfix]

/-- Reinstating the signed phase reads the screened coefficient on the joint cell event. -/
theorem section_ae (ha : a.dyad = j) (u : Carrier I j) :
    ∀ᵐ z : ℝ × Space3 ∂baseMeasure, ∀ᵐ e : Front.Fine × ℝ ∂fibreMeasure,
      a.phase b z.1 • sectionMap I j a b u z e =
        if e.1.1.1 = j ∧ a.good z.1 e.2 then
          (residual).right.pull (OccupiedTravel.cut x a z.1 z.2) (u (e.1, z.1, e.2, z.2))
        else 0 := by
  let m := mask I j a u
  filter_upwards [reindex_ae labels x.H a b (screen x residual a labels m),
    ae_sections I j (screen_ae x residual a labels m),
    ae_sections I j (mask_ae_dyad I j a ha u)] with z hval hscreen hmask
  filter_upwards [hval, hscreen, hmask] with e hval hscreen hmask
  change a.phase b z.1 • sectionMap I j a b u z e =
    screen x residual a labels m (e.1, z.1, e.2, z.2) at hval
  change screen x residual a labels m (e.1, z.1, e.2, z.2) =
    (residual).right.pull (OccupiedTravel.cut x a z.1 z.2) (m (e.1, z.1, e.2, z.2)) at hscreen
  change m (e.1, z.1, e.2, z.2) =
    (if e.1.1.1 = j ∧ a.good z.1 e.2 then u (e.1, z.1, e.2, z.2) else 0) at hmask
  rw [hval, hscreen, hmask]
  split_ifs <;> simp only [map_zero]

end QG.Scalar.Binding.OccupiedSection
