import QG.Canonical.BlackHoles.MovingProduct
import QG.Canonical.BlackHoles.ReleasedColumn
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockFibreL2

/-! Reorder the joint release field into moving-cell sections and undo its signed phase. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Binding.OccupiedReindex

open QG.Scalar.Microscopic.ClockFibreL2 (productCurryₗᵢ ae_productCurry_coe)

local notation "Base" => (ℝ × Space3)
local notation "Fibre" => (Front.Fine × ℝ)

private def swapTimes : (ℝ × ℝ × Space3) ≃ᵐ (ℝ × ℝ × Space3) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Space3)).trans
      MeasurableEquiv.prodAssoc)

private theorem swapTimes_measurePreserving :
    MeasurePreserving swapTimes volume volume := by
  let t : Measure ℝ := volume
  let p : Measure Space3 := volume
  exact (measurePreserving_prodAssoc t t p).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id p)).comp
      ((measurePreserving_prodAssoc t t p).symm MeasurableEquiv.prodAssoc))

/-- Read the moving base and the label–frequency fibre in joint order. -/
def reorder : Base × Fibre ≃ᵐ JointIndex :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Front.Fine).prodCongr swapTimes))

@[simp] theorem reorder_apply (p : Base × Fibre) :
    reorder p = (p.2.1, p.1.1, p.2.2, p.1.2) := rfl

@[simp] theorem reorder_symm_apply (p : JointIndex) :
    reorder.symm p = ((p.2.1, p.2.2.2), (p.1, p.2.2.1)) := rfl

variable (μ : Measure Front.Fine)

local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))
local notation "base" => (volume : Measure Base)
local notation "fibre" => (μ.prod (volume : Measure ℝ))

section MeasureTransport

variable [SFinite μ]

theorem reorder_measurePreserving : MeasurePreserving reorder ((base).prod fibre) joint :=
  ((MeasurePreserving.id μ).prod swapTimes_measurePreserving).comp
    ((measurePreserving_prodAssoc μ (volume : Measure ℝ) base).comp
      Measure.measurePreserving_swap)

theorem reorder_symm_measurePreserving : MeasurePreserving reorder.symm joint ((base).prod fibre) :=
  (reorder_measurePreserving μ).symm reorder

theorem ae_joint_iff {P : JointIndex → Prop}
    (hP : NullMeasurableSet {p | P p} joint) :
    (∀ᵐ p ∂joint, P p) ↔ ∀ᵐ z : Base ∂base, ∀ᵐ e : Fibre ∂fibre,
      P (e.1, z.1, e.2, z.2) := by
  have hf := (reorder_measurePreserving μ).quasiMeasurePreserving
  constructor
  · intro h
    exact Measure.ae_ae_of_ae_prod (hf.ae h)
  · intro h
    have hprod : ∀ᵐ p ∂((base).prod fibre), P (reorder p) := by
      have hm : NullMeasurableSet {p | ¬ P (reorder p)} ((base).prod fibre) :=
        hP.compl.preimage hf
      rw [ae_iff, Measure.prod_apply₀ hm]
      calc
        _ = ∫⁻ _ : Base, 0 ∂base := by
          apply lintegral_congr_ae
          filter_upwards [h] with z hz
          exact ae_iff.mp hz
        _ = 0 := lintegral_zero
    filter_upwards [(reorder_symm_measurePreserving μ).quasiMeasurePreserving.ae hprod]
      with p hp
    simpa only [reorder.apply_symm_apply] using hp

end MeasureTransport

local instance : MeasurableSpace.CountablyGenerated Front.Fine := by
  let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  exact MeasurableSpace.instCountablyGeneratedProd

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

variable (H : Hilbert) (a : Cell) (b : ℝ)

local instance : MeasurableSpace H.E := borel _
local instance : BorelSpace H.E := ⟨rfl⟩

private def inversePhase (p : Base × Fibre) : ℂ :=
  conj (a.phase b p.1.1)

private theorem phase_norm (d : ℝ) : ‖a.phase b d‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem inversePhase_measurable : Measurable (inversePhase a b) := by
  unfold inversePhase Cell.phase cis
  fun_prop

private theorem inversePhase_smul_norm (p : Base × Fibre) (v : H.E) :
    ‖inversePhase a b p • v‖ = ‖v‖ := by
  rw [norm_smul, inversePhase, Complex.norm_conj, phase_norm, one_mul]

private theorem memLp_unphase (u : Lp H.E 2 ((base).prod fibre)) :
    MemLp (fun p => inversePhase a b p • u p) 2 ((base).prod fibre) :=
  (Lp.memLp u).congr_norm
    ((inversePhase_measurable a b).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun p => (inversePhase_smul_norm H a b p (u p)).symm)

private def unphase (u : Lp H.E 2 ((base).prod fibre)) : Lp H.E 2 ((base).prod fibre) :=
  (memLp_unphase μ H a b u).toLp _

private theorem unphase_ae (u : Lp H.E 2 ((base).prod fibre)) :
    ⇑(unphase μ H a b u) =ᵐ[(base).prod fibre] fun p => inversePhase a b p • u p :=
  (memLp_unphase μ H a b u).coeFn_toLp

private def unphaseₗᵢ : Lp H.E 2 ((base).prod fibre) →ₗᵢ[ℂ] Lp H.E 2 ((base).prod fibre) where
  toFun := unphase μ H a b
  map_add' u v := by
    apply Lp.ext
    filter_upwards [unphase_ae μ H a b (u + v), unphase_ae μ H a b u, unphase_ae μ H a b v,
      Lp.coeFn_add u v, Lp.coeFn_add (unphase μ H a b u) (unphase μ H a b v)]
      with p huv hu hv hsum hsum'
    rw [huv, hsum, hsum', Pi.add_apply, Pi.add_apply, hu, hv, smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [unphase_ae μ H a b (c • u), unphase_ae μ H a b u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (unphase μ H a b u)] with p hcu hu hsmul hsmul'
    rw [RingHom.id_apply, hcu, hsmul, hsmul', Pi.smul_apply, Pi.smul_apply, hu, smul_comm]
  norm_map' u := by
    change ‖unphase μ H a b u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (unphase_ae μ H a b u)]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (memLp_unphase μ H a b u).aestronglyMeasurable (Lp.aestronglyMeasurable u)
      (ae_of_all _ fun p => inversePhase_smul_norm H a b p (u p)))

variable [SFinite μ]

private def pullback : Lp H.E 2 joint →ₗᵢ[ℂ] Lp H.E 2 ((base).prod fibre) :=
  Lp.compMeasurePreservingₗᵢ ℂ reorder (reorder_measurePreserving μ)

/-- The phase-corrected Bochner sections of the original joint L² field. -/
def reindex : Lp H.E 2 joint →ₗᵢ[ℂ] Lp (Lp H.E 2 fibre) 2 base :=
  productCurryₗᵢ.comp ((unphaseₗᵢ μ H a b).comp (pullback μ H))

theorem reindex_ae (u : Lp H.E 2 joint) :
    ∀ᵐ z : Base ∂base, ∀ᵐ e : Fibre ∂fibre,
      a.phase b z.1 • reindex μ H a b u z e = u (e.1, z.1, e.2, z.2) := by
  have hp : ⇑(pullback μ H u) =ᵐ[(base).prod fibre] fun p => u (reorder p) :=
    Lp.coeFn_compMeasurePreserving u (reorder_measurePreserving μ)
  filter_upwards [ae_productCurry_coe (unphase μ H a b (pullback μ H u)),
    Measure.ae_ae_eq_curry_of_prod (unphase_ae μ H a b (pullback μ H u)),
    Measure.ae_ae_eq_curry_of_prod hp] with z hsection hphase hpull
  filter_upwards [hsection, hphase, hpull] with e hsection hphase hpull
  change a.phase b z.1 • productCurryₗᵢ (unphase μ H a b (pullback μ H u)) z e = _
  change unphase μ H a b (pullback μ H u) (z, e) =
    conj (a.phase b z.1) • pullback μ H u (z, e) at hphase
  change pullback μ H u (z, e) = u (reorder (z, e)) at hpull
  rw [hsection, hphase, hpull, reorder_apply, smul_smul, Complex.mul_conj', phase_norm]
  simp

end QG.Scalar.Binding.OccupiedReindex
