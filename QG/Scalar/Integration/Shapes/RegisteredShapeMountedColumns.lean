import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalMount

/-! Reuse the raw parity choice after registration. The canonical
installed columns agree for every digit and every stored label. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.ScalarModel hiding axis
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open PhysicalFillingOpening (HighLevel)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {w : Field x} {f : Factors x} {J : ℝ} {B : Canonical.BH.System w f J F}
    {s : ScalarModel.BH.IdleLaw.Setting} (O : Canonical.BH.IdleLaw.Opening B s)
    {b : Radius} {p : Body.Calibration b} {τ C rate count ext : ℝ}
    {bound : ℕ → ℝ} {hard : ℝ → x.H.E}

open PhysicalInstalledParityFilling (MountedMesh Installed)
open PhysicalLowBodyRotation (bodies lowAxes)
open PhysicalInstalledPartnerBody (Assembly)
open PhysicalStoredBodyTransport (level_assemble_reads assembly_of_largeAxes)
open private high_level_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open private axis from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes

variable (U : OriginalMount p O.ports τ C rate count ext bound hard)

namespace OriginalMount

local notation "W" => U.axes
local notation "A" => U.axes.partner

/-- The fixed slice of the raw partner basis supplies the ordinary
body and its exact incoming support. -/
def largeAxes : PhysicalBodyAxes.LargeAxes O p τ C where
  axis j _ := (W).axis j
  large j h := (W).large j (high_level_pos h) h
  basis j j' h h' k k' := by
    have h0 := (A).basis j (high_level_pos h) h j' (high_level_pos h') h' k k' (A).slice (A).slice
    rw [(A).fixedSlice, (A).fixedSlice] at h0
    simpa only [Prod.mk.injEq, and_true] using h0
  support j h k := by
    rw [← (A).fixedSlice j k]
    intro n
    filter_upwards [(A).support j (high_level_pos h) h k (A).slice n] with q hq σ hn
    exact (hq σ hn).1

def storedFrame : PhysicalInstalledStoredFrame.Family O τ C where
  port_margin := U.ports
  mesh_margin := U.design
  column i := (A).partner i.1
  carries i := (A).carries i.1 (high_level_pos i.2) i.2
  stored i := (A).stored i.1 (high_level_pos i.2) i.2
  wave := U.wave

variable (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Set.Ioc 0 (1/2048))

def mesh : MountedMesh p O τ (C / 2) rate count ext bound where
  atLevel := U.level
  count_le := U.count_le
  mass_ge_one i := by
    have hr₁ : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
    exact (Real.one_le_rpow hr₁ (by norm_num : (0 : ℝ) ≤ 9/10)).trans i.2.le
  narrow := ⟨hr.2.1, hr.2.2.trans (by norm_num)⟩
  cross i i' ne k k' X Y := by
    rw [← U.filling i, ← U.filling i']
    apply (W).restored
    exact fun h => ne (Subtype.ext (congrArg Prod.fst h))

/-- The same compressed levels and shell now serve the canonical
installed parity graph. -/
def installed : Installed (mesh O U hr) hf hr hard where
  large := largeAxes O U
  stored := storedFrame O U
  assembly := assembly_of_largeAxes (lowAxes B.H s x) (largeAxes O U) hf hr
    (mesh O U hr).axes (by rw [← U.half]; exact (W).geometry)
    (half_le_self (W).positive.le) U.filling U.slice
  hard_eq i := ((level_assemble_reads (lowAxes B.H s x) (largeAxes O U) hf hr i).2.1).trans
    (U.shell i)
  filling_eq j h k := congrFun (U.filling ⟨j,h⟩) k

local notation "base" => bodies O (largeAxes O U) hf hr

theorem installed_axis : (base).axis = (W).axis := by
  funext j k
  change axis (lowAxes B.H s x) (largeAxes O U) j k = _
  by_cases h : j = 0
  · subst j
    rw [axis, ite_eq_left rfl, U.empty]
  rw [axis, ite_eq_right h]
  split
  · rfl
  · rename_i hl
    exact ((W).digit j (Nat.pos_of_ne_zero h) (le_of_not_gt hl) k).symm

theorem installed_partner : (installed O U hf hr).assembly.install.axis = (A).axis := by
  let Q := (installed O U hf hr).assembly
  funext j k a
  by_cases h : threshold s < mass s j
  · let i : HighLevel s := ⟨j,h⟩
    apply BandFockProduct.eq_of_coherent
    intro g hg
    have reads := level_assemble_reads (lowAxes B.H s x) (largeAxes O U) hf hr i
    rw [Q.install.product j (high_level_pos h) h k a g hg,
      (A).product j (high_level_pos h) h k a g hg, Q.partner_high i a]
    change ⟪_, (PhysicalInstalledPartnerBody.level base i).filling k⟫_ℂ * ⟪_, (PhysicalInstalledPartnerBody.level base i).hard⟫_ℂ * _ = _
    erw [reads.1, reads.2.1]
    rfl
  · change Q.axis j k a = _
    rw [U.lowPartner j (le_of_not_gt h), ← installed_axis O U hf hr]
    exact dite_eq_right h

end OriginalMount

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
