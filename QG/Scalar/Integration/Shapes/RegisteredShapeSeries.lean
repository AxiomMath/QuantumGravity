import QG.Scalar.Integration.Shapes.RegisteredShapeSignal
import QG.Scalar.Integration.Shapes.RegisteredShapeForwardSum

/-! The unregistered strong sum of the signed physical slots at one key. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.EmissionSpace (Residual)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (scalarClockBand_of_index)
open ShapeGrid (Signal Column signalCoefficient signedRecoil)

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem sum_slots {H : Hilbert} (V : Slot → E →L[ℂ] H.E)
    (apart : Pairwise fun z z' => ∀ u v, ⟪V z u, V z' v⟫_ℂ = 0)
    (bound : ∀ u (S : Finset Slot), ∑ z ∈ S, ‖V z u‖ ^ 2 ≤ ‖u‖ ^ 2) :
    ∃ T : E →L[ℂ] H.E, ∀ u, HasSum (fun z => V z u) (T u) ∧ ‖T u‖ ≤ ‖u‖ := by
  have ranges : OrthogonalFamily ℂ (fun z => (V z).range)
      (fun z => (V z).range.subtypeₗᵢ) := by
    intro z z' h u v
    obtain ⟨a, ha⟩ := u.property
    obtain ⟨b, hb⟩ := v.property
    change ⟪(u : H.E), (v : H.E)⟫_ℂ = 0
    rw [← ha, ← hb]
    exact apart h a b
  let a (u : E) (z : Slot) : (V z).range := ⟨V z u, u, rfl⟩
  have series (u : E) : HasSum (fun z => V z u) (∑' z, V z u) :=
    ((ranges.summable_iff_norm_sq_summable (a u)).mpr
      (summable_of_sum_le (fun _ => sq_nonneg _) (bound u))).hasSum
  have norm (u : E) : ‖∑' z, V z u‖ ≤ ‖u‖ := by
    refine le_of_tendsto (series u).norm (Eventually.of_forall fun S => ?_)
    exact le_of_sq_le_sq ((ranges.norm_sum (a u) S).trans_le (bound u S)) (norm_nonneg u)
  let L : E →ₗ[ℂ] H.E :=
    { toFun := fun u => ∑' z, V z u
      map_add' := fun u v =>
        (series (u+v)).unique (((series u).add (series v)).congr_fun (fun z => (V z).map_add u v))
      map_smul' := fun b u =>
        (series (b • u)).unique (((series u).const_smul b).congr_fun (fun z => (V z).map_smul b u)) }
  exact ⟨L.mkContinuous 1 fun u => (norm u).trans_eq (one_mul _).symm,
    fun u => ⟨series u, norm u⟩⟩

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N) (q : D.Key) [IsProbabilityMeasure (D.μ q)]

omit [IsProbabilityMeasure (D.μ q)] in
private theorem chart_pole : ∀ odd j, AEMeasurable (fun a : Row => (D.chart q).pole a.shape j)
      ((rows (D.μ q) odd).restrict ((D.chart q).domain odd)) := by
    obtain ⟨ι, countable, P, i, window, eq⟩ := D.physical q
    rw [eq]
    exact fun _ j => (QG.Scalar.Microscopic.PhysicalPolygonCarrier.pole_measurable P i window (D.uniform q) j).aemeasurable

/-- For different arms disjoint carrier support suffices. Within
one arm we only need the original coefficient pairing. -/
private theorem slot_apart {z z' : Slot} {u v : x.H.E}
    {U V : Lp x.H.E 2 (polygonMeasure (D.μ q))}
    (hu : Column x (D.chart q) z U u) (hv : Column x (D.chart q) z' V v)
    (same : arm z = arm z' → ⟪U, V⟫_ℂ = 0) : ⟪u, v⟫_ℂ = 0 := by
  rw [ShapeGrid.column_inner x (D.chart q) (D.ordered q).jacobianMeasurable (D.chart_pole q) hu hv]
  by_cases ha : arm z = arm z'
  · exact same ha
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu.source, hv.source] with p hup hvp
  by_cases h : U p = 0
  · simp [h]
  have : V p = 0 := not_ne_iff.mp fun hn => ha ((hup h).1.symm.trans (hvp hn).1)
  simp [this]

variable (keys : ∀ j, MemLp ((D.packed q).key j) 2 volume ∧
      ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve (D.s q) / 2) (2 * reserve (D.s q)) →
        (D.packed q).key j ζ = 0)
    (R : Slot → Canonical.PartnerFrame.Signs → E →L[ℂ] Signal x (D.μ q))

local notation "square" => fun j => (keys j).1
local notation "coef[" z "]" => signalCoefficient x (D.shapes q) (D.mesh q) z square (R z)

/-- A key projection is used only to extend the sum away from the
allowed coefficients. On that range the original signals determine
all columns, their forward span, and the whole strong sum. -/
theorem exists_signal_sum (late : 100 ≤ (D.s q).1) (hw : Windows (D.s q) (D.C q))
    (allowed : E → Prop) (K : E →L[ℂ] E)
    (range : ∀ u, allowed (K u)) (contract : ∀ u, ‖K u‖ ≤ ‖u‖)
    (fixed : ∀ u, allowed u → K u = u)
    (budget : ∀ u, allowed u → ∀ S : Finset Slot, (∑ z ∈ S, ∑ e, ‖R z e u‖ ^ 2) ≤ ‖u‖ ^ 2)
    (residual : ∀ u, allowed u → ∀ z e j, Residual x QG.Scalar.Binding.radiusCalibration (D.s q) (D.μ q)
      (D.initial q) (D.mesh q).partner (D.τ q) (D.C q)
      ⇑(signedRecoil x (D.packed q) square (fun a => R z a u) e j))
    (gram : ∀ z z' : Slot, z ≠ z' → arm z = arm z' →
      ∀ u v, allowed u → allowed v → ⟪coef[z] u, coef[z'] v⟫_ℂ = 0) :
    ∃ T : E →L[ℂ] x.H.E, (∀ u, ‖T u‖ ≤ ‖u‖) ∧
      ∀ u, allowed u → T u ∈ closure (Submodule.span ℂ (D.forward q) : Set x.H.E) ∧
        ∃ f : Slot → x.H.E, HasSum f (T u) ∧
          ∀ z, Column x (D.chart q) z (coef[z] u) (f z) := by
  have pos : 0 < reserve (D.s q) := by
    have h : (2:ℝ)^2 ≤ r (D.s q).1 :=
      pow_le_pow_right₀ (by norm_num) ((by decide : 2 ≤ 100).trans late)
    have he : 1 < (D.s q).2.1 := by linarith only [h, (D.band q).1]
    exact div_pos (zero_lt_one.trans he) (Real.sqrt_pos.mpr (Real.log_pos he))
  have positive (j : Fin (D.packed q).n) : ∀ᵐ ζ ∂volume, ζ ∉ Ioi (0:ℝ) → (D.packed q).key j ζ = 0 := by
    filter_upwards [(keys j).2] with ζ hz hout
    exact hz (fun hζ => hout ((half_pos pos).trans_le hζ.1))
  obtain ⟨insert, _, acts⟩ := ShapeGrid.exists_insertion x (D.chart q)
    (D.ordered q).jacobianMeasurable (D.chart_pole q)
  let V (z : Slot) := insert.comp ((coef[z]).comp K)
  have placed (z : Slot) (u : E) :
      Column x (D.chart q) z (coef[z] (K u)) (V z u) ∧
      V z u ∈ Submodule.span ℂ (D.forward q) := by
    obtain ⟨v, column, mem⟩ := D.exists_forward_sum q hw
      (scalarClockBand_of_index _ late) keys z _ (residual _ (range u) z) _
      (ShapeGrid.signalCoefficient_ae x (D.shapes q) (D.mesh q) z square (R z) (K u))
    change Column _ _ _ _ (insert (coef[z] (K u))) ∧ insert (coef[z] (K u)) ∈ _
    rw [acts z _ _ column]
    exact ⟨column, mem⟩
  have apart : Pairwise fun z z' => ∀ u v, ⟪V z u, V z' v⟫_ℂ = 0 := by
    intro z z' h u v
    exact D.slot_apart q (placed z u).1 (placed z' v).1
      (fun ha => gram z z' h ha _ _ (range u) (range v))
  have bound (u : E) (S : Finset Slot) : ∑ z ∈ S, ‖V z u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine (Finset.sum_le_sum (fun z _ => ?_)).trans
      ((budget _ (range u) S).trans (pow_le_pow_left₀ (norm_nonneg _) (contract u) 2))
    rw [(placed z u).1.norm]
    exact ShapeGrid.signalCoefficient_bound x (D.shapes q) (D.mesh q) z square (R z) positive (K u)
  obtain ⟨T, sum⟩ := sum_slots (H := x.H) V apart bound
  refine ⟨T, fun u => (sum u).2, fun u hu => ⟨?_, _, (sum u).1, fun z => ?_⟩⟩
  · apply isClosed_closure.mem_of_tendsto (sum u).1
    exact Eventually.of_forall fun S => subset_closure
      (Submodule.sum_mem _ fun z _ => (placed z u).2)
  · simpa only [fixed u hu] using (placed z u).1

end QG.Scalar.Integration.RegisteredEmission.RawCopies
