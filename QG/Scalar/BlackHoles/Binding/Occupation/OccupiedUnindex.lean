import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReindex
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! Assemble phase-corrected occupied sections back into the original joint release field. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)

namespace QG.Scalar.Binding.OccupiedReindex

open QG.Scalar.Records.RotorFubini (productFubini ae_productFubini_coe)

local notation "Base" => (ℝ × Space3)
local notation "Fibre" => (Front.Fine × ℝ)

local instance : MeasurableSpace.CountablyGenerated Front.Fine := by
  let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  exact MeasurableSpace.instCountablyGeneratedProd

variable (μ : Measure Front.Fine) [SFinite μ] (H : Hilbert) (a : Cell) (b : ℝ)

local notation "joint" => (Measure.prod μ (volume : Measure (ℝ × ℝ × Space3)))
local notation "base" => (volume : Measure Base)
local notation "fibre" => (Measure.prod μ (volume : Measure ℝ))

/-- The section isometry reaches every square-integrable field of occupied sections. -/
theorem reindex_surjective : Function.Surjective (reindex μ H a b) := by
  intro u
  let C := productFubini (V := H.E) base fibre
  let v := C.symm u
  let g (p : JointIndex) := a.phase b p.2.1 • v (reorder.symm p)
  have hv : MemLp (⇑v ∘ reorder.symm) 2 joint :=
    (Lp.memLp v).comp_measurePreserving (reorder_symm_measurePreserving μ)
  have hphase : Measurable (fun p : JointIndex => a.phase b p.2.1) := by
    unfold Cell.phase cis
    fun_prop
  have hg : MemLp g 2 joint := hv.congr_norm
    (hphase.aestronglyMeasurable.smul hv.aestronglyMeasurable) (ae_of_all _ fun p => by
      change ‖v (reorder.symm p)‖ = ‖a.phase b p.2.1 • v (reorder.symm p)‖
      rw [norm_smul, show ‖a.phase b p.2.1‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul])
  let w := hg.toLp g
  refine ⟨w, Lp.ext ?_⟩
  have hw : ∀ᵐ p : Base × Fibre ∂(Measure.prod base fibre), w (reorder p) = g (reorder p) :=
    (reorder_measurePreserving μ).quasiMeasurePreserving.ae
      (show ∀ᵐ p : JointIndex ∂joint, w p = g p from hg.coeFn_toLp)
  have hsection : ∀ᵐ z : Base ∂base, ⇑(u z) =ᵐ[fibre] fun e => v (z, e) := by
    have he := ae_productFubini_coe v
    change ∀ᵐ z : Base ∂base, ⇑(C v z) =ᵐ[fibre] fun e => v (z, e) at he
    rwa [C.apply_symm_apply u] at he
  filter_upwards [reindex_ae μ H a b w, Measure.ae_ae_of_ae_prod hw, hsection] with z hr hw hz
  apply Lp.ext
  filter_upwards [hr, hw, hz] with e hre hew heu
  apply smul_right_injective H.E (Complex.exp_ne_zero _ : a.phase b z.1 ≠ 0)
  change a.phase b z.1 • reindex μ H a b w z e = a.phase b z.1 • u z e
  change w (reorder (z, e)) = a.phase b z.1 • v (reorder.symm (reorder (z, e))) at hew
  change a.phase b z.1 • reindex μ H a b w z e = w (reorder (z, e)) at hre
  rw [hre, hew, reorder.symm_apply_apply, heu]

/-- Restore the physical phase and the original joint order. -/
def unindex : Lp (Lp H.E 2 fibre) 2 base ≃ₗᵢ[ℂ] Lp H.E 2 joint :=
  (LinearIsometryEquiv.ofSurjective (reindex μ H a b) (reindex_surjective μ H a b)).symm

@[simp] theorem reindex_unindex (u : Lp (Lp H.E 2 fibre) 2 base) :
    reindex μ H a b (unindex μ H a b u) = u :=
  (unindex μ H a b).symm_apply_apply u

@[simp] theorem unindex_reindex (u : Lp H.E 2 joint) :
    unindex μ H a b (reindex μ H a b u) = u :=
  (unindex μ H a b).apply_symm_apply u

theorem unindex_ae (u : Lp (Lp H.E 2 fibre) 2 base) :
    ∀ᵐ z : Base ∂base, ∀ᵐ e : Fibre ∂fibre,
      unindex μ H a b u (e.1, z.1, e.2, z.2) = a.phase b z.1 • u z e := by
  simpa only [reindex_unindex] using (reindex_ae μ H a b (unindex μ H a b u)).mono fun _ hz =>
    hz.mono fun _ he => he.symm

end QG.Scalar.Binding.OccupiedReindex
