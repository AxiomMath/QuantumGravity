import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockResolution
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreAges
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreUnitary

/-! Native key and age masks preserve the completed centre-momentum cut. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution (CentreL2 centreMomentum completedMomentum_iff_literalCentreMomentum
  literalCentreMomentum literalCentreMomentum_sections nativeLabel nativeLabel_measurable)
open private centreMomentum_norm from QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreUnitary

set_option autoImplicit false
set_option maxHeartbeats 1500000

local instance lineNativeMaskMeasurable : MeasurableSpace completedHilbert.E := borel _
local instance lineNativeMaskBorel : BorelSpace completedHilbert.E := ⟨rfl⟩

variable (c : Constants) (μ : Measure Front.Fine)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "vol" => (volume : Measure Space3)
local notation "age" => (volume : Measure ℝ)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "V" => Lp completedHilbert.E 2 release
local notation "Φ" => literalCentreMomentum (x := X) μ

private abbrev lineReleaseAssoc : ((Front.Fine × ℝ) × Space3) ≃ᵐ ReleaseIndex :=
  MeasurableEquiv.prodAssoc

private theorem lineRelease_ae_sections {Pr : ReleaseIndex → Prop}
    (h : ∀ᵐ p ∂release, Pr p) :
    ∀ᵐ u : Front.Fine × ℝ ∂μ.prod age, ∀ᵐ p ∂vol, Pr (u.1,u.2,p) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_prodAssoc μ age vol).quasiMeasurePreserving.ae h)

private theorem lineRelease_ae_of_sections {Pr : ReleaseIndex → Prop}
    (hPr : MeasurableSet {p | Pr p})
    (h : ∀ᵐ u : Front.Fine × ℝ ∂μ.prod age, ∀ᵐ p ∂vol, Pr (u.1,u.2,p)) :
    ∀ᵐ p ∂release, Pr p := by
  have hAssoc : MeasurePreserving lineReleaseAssoc ((μ.prod age).prod vol) release :=
    measurePreserving_prodAssoc μ age vol
  rw [← hAssoc.map_eq]
  apply (lineReleaseAssoc.measurableEmbedding.ae_map_iff (p := Pr)).mpr
  exact (Measure.ae_prod_iff_ae_ae (lineReleaseAssoc.measurable hPr)).mpr h

/-- The centre transform preserves multiplication by a native label mask
because the mask is constant over every centre fibre. -/
private theorem lineNativeMask_momentum_read (v : V) {U : Set ClockLabel} (hu : MeasurableSet U) :
    Φ (mask (nativeLabel_measurable hu) v) =ᵐ[release] (nativeLabel ⁻¹' U).indicator (Φ v) := by
  let w : V := mask (nativeLabel_measurable hu) v
  let S := nativeLabel ⁻¹' U
  have hS : MeasurableSet S := nativeLabel_measurable hu
  let mv : V := Φ v
  let mw : V := Φ w
  change ∀ᵐ p ∂release, mw p = S.indicator mv p
  apply lineRelease_ae_of_sections μ (measurableSet_eq_fun
    (Lp.stronglyMeasurable mw).measurable ((Lp.stronglyMeasurable mv).measurable.indicator hS))
  filter_upwards [literalCentreMomentum_sections (x := X) μ v,
    literalCentreMomentum_sections (x := X) μ w, lineRelease_ae_sections μ (mask_ae hS v)]
    with u hv hw hmask
  obtain ⟨f, hf, hΦf⟩ := hv
  obtain ⟨g, hg, hΦg⟩ := hw
  have hMem (p : Space3) : (u.1,u.2,p) ∈ S ↔ nativeLabel (u.1,u.2,0) ∈ U := Iff.rfl
  by_cases hKeep : nativeLabel (u.1,u.2,0) ∈ U
  · have hg' : g = f := by
      apply Lp.ext
      filter_upwards [hg, hf, hmask] with p hgp hfp hp
      change w (u.1,u.2,p) = S.indicator v (u.1,u.2,p) at hp
      exact hgp.trans (hp.trans ((indicator_of_mem ((hMem p).mpr hKeep) v).trans hfp.symm))
    filter_upwards [hΦg, hΦf] with p hp hq
    rw [indicator_of_mem ((hMem p).mpr hKeep)]
    exact hp.symm.trans ((congrArg (fun z => centreMomentum z p) hg').trans hq)
  · have hg₀ : g = 0 := by
      apply Lp.ext
      filter_upwards [hg, hmask, Lp.coeFn_zero completedHilbert.E 2 vol] with p hgp hp h₀
      change w (u.1,u.2,p) = S.indicator v (u.1,u.2,p) at hp
      exact hgp.trans (hp.trans
        ((indicator_of_notMem (fun h => hKeep ((hMem p).mp h)) v).trans h₀.symm))
    rw [hg₀, map_zero] at hΦg
    filter_upwards [hΦg, Lp.coeFn_zero completedHilbert.E 2 vol] with p hp h₀
    rw [indicator_of_notMem (fun h => hKeep ((hMem p).mp h))]
    exact hp.symm.trans h₀

/-- Every measurable native label event preserves the completed momentum
restriction on the original, uninstalled release measure. -/
theorem lineNativeMask_momentum [IsFiniteMeasure μ] (j : ℕ) (v : V)
    (hv : completedMomentum (x := X) μ j v) {U : Set ClockLabel} (hu : MeasurableSet U) :
    completedMomentum (x := X) μ j (mask (nativeLabel_measurable hu) v) := by
  apply (completedMomentum_iff_literalCentreMomentum (x := X) μ j _).mpr
  filter_upwards [(completedMomentum_iff_literalCentreMomentum (x := X) μ j v).mp hv,
    lineNativeMask_momentum_read c μ v hu] with p hSupport hp hNonzero
  by_cases h : p ∈ nativeLabel ⁻¹' U
  · rw [indicator_of_mem h] at hp
    exact hSupport (fun hZero => hNonzero (hp.trans hZero))
  · rw [indicator_of_notMem h] at hp
    exact (hNonzero hp).elim

/-- The momentum cut on the original release measure forces the
untransformed coefficient to vanish away from the same dyad. -/
theorem lineNativeMask_dyad [IsFiniteMeasure μ] (j : ℕ) (v : V)
    (hv : completedMomentum (x := X) μ j v) :
    ∀ᵐ p ∂release, v p ≠ 0 → (nativeLabel p).1.1 = j := by
  have hDyad : MeasurableSet {p : ReleaseIndex | (nativeLabel p).1.1 = j} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp nativeLabel_measurable))
      measurable_const
  have hNonzero : MeasurableSet {p : ReleaseIndex | v p ≠ 0} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable measurable_const).compl
  apply lineRelease_ae_of_sections μ (hNonzero.imp hDyad)
  have hSupport := (completedMomentum_iff_literalCentreMomentum (x := X) μ j v).mp hv
  filter_upwards [literalCentreMomentum_sections (x := X) μ v, lineRelease_ae_sections μ hSupport]
    with u hu hs
  obtain ⟨f, hf, hΦf⟩ := hu
  by_cases h : u.1.1.1 = j
  · exact ae_of_all _ fun _ _ => h
  · have hFourierZero : centreMomentum f = 0 := by
      apply Lp.ext
      filter_upwards [hΦf, hs, Lp.coeFn_zero completedHilbert.E 2 vol] with p hp hsp h₀
      have hZero := not_ne_iff.mp (fun hn => h (hsp hn).1)
      exact hp.trans (hZero.trans h₀.symm)
    have hFourierNorm : ‖centreMomentum f‖ = 0 :=
      (congrArg (fun g : CentreL2 completedHilbert => ‖g‖) hFourierZero).trans norm_zero
    have hf₀ : f = 0 := norm_eq_zero.mp ((centreMomentum_norm f).symm.trans hFourierNorm)
    rw [hf₀] at hf
    filter_upwards [hf, Lp.coeFn_zero completedHilbert.E 2 vol] with p hp h₀ hn
    exact (hn (hp.symm.trans h₀)).elim

end QG.Scalar.Integration.RegisteredClockBlocks
