import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenChart
import QG.Scalar.BlackHoles.Microscopic.Clocks.AgeMultipliers

/-! Multipliers in the original age and centre coordinates descend from
the frozen field chart to the complementary old read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.BH.OldSource
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

open QG.Canonical.BH.IdleLaw (Opening RecoilSpace gamma)
open private insertion from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeed

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : IdleLaw.Setting} {hr : 0 < r s.1}
  {n m : ℕ} {frames : QG.Canonical.BH.IdleLaw.Frames s n m} {S : Sections x frames}
  (L : Labelled a (r s.1) hr S) (D : Split x.H x.H x.H)

local notation "ν" => (volume : Measure Four)

variable [IsSeparable (a.released.placement (r s.1)).labelMeasure]
  [SFinite (a.released.placement (r s.1)).labelMeasure]

/-- A scalar acting only on recoil descends through the isometry that
adds the measured original labels. The equality is on the same recoil
measure and retains both its age and centre coordinates. -/
theorem of_lift_smul {g : Four → ℂ} (hg : Measurable g) {u v : RecoilSpace x.H}
    (h : lift L D u =ᵐ[measure a (r s.1)] fun p => g p.2 • lift L D v p) :
    u =ᵐ[ν] fun q => g q • v q := by
  borelize x.H.E
  have hm : MeasurableSet {p : Front.Fine × Four | lift L D u p = g p.2 • lift L D v p} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((hg.comp measurable_snd).smul (Lp.stronglyMeasurable _).measurable)
  have hprod : ∀ᵐ q ∂ν, ∀ᵐ p ∂(a.released.placement (r s.1)).labelMeasure, lift L D u (p, q) = g q • lift L D v (p, q) :=
    (Measure.ae_ae_comm hm).mp ((Measure.ae_prod_iff_ae_ae hm).mp h)
  filter_upwards [hprod, lift_fibre L D u, lift_fibre L D v] with q hq hu hv
  apply (read L D).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [hq, hu, hv, Lp.coeFn_smul (g q) (read L D (v q))] with p hq' hu' hv' hg'
  rw [hg', Pi.smul_apply, ← hu', ← hv']
  exact hq'

/-- In particular, the literal age projection descends to the recoil
field with its centre variable preserved. -/
theorem of_lift_ageMask {I : Set ℝ} (hI : MeasurableSet I) {u v : RecoilSpace x.H}
    (h : lift L D u =ᵐ[measure a (r s.1)] fun p =>
      if p.2.1 ∈ I then lift L D v p else 0) :
    u =ᵐ[ν] fun q => if q.1 ∈ I then v q else 0 := by
  let g : Four → ℂ := (Prod.fst ⁻¹' I).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator (measurable_fst hI)
  have h' : lift L D u =ᵐ[measure a (r s.1)] fun p => g p.2 • lift L D v p := by
    filter_upwards [h] with p hp
    by_cases hmem : p.2.1 ∈ I <;> simp [hp, g, hmem]
  filter_upwards [of_lift_smul L D hg h'] with q hq
  by_cases hmem : q.1 ∈ I <;> simp [hq, g, hmem]

variable {P : Opening B s} {S' : Sections x P.frame}

/-- The complementary section read preserves the actual angle on each
age. Both columns use one fixed old split and the original lift. -/
theorem oldRead_opening (E : Labelled a (r s.1) hr S')
    (U : x.H.E →L[ℂ] RecoilSpace x.H) (j : Fin P.orient) {v z : x.H.E}
    (h : lift E D (U z) =ᵐ[measure a (r s.1)] fun p =>
      Real.sin (gamma P p.2.1) • lift E D (U v) p) :
    (fun q => PhysicalFeed.oldRead S' D U j z q) =ᵐ[ν]
      fun q => Real.sin (gamma P q.1) • PhysicalFeed.oldRead S' D U j v q := by
  let g : Four → ℂ := fun q => (Real.sin (gamma P q.1) : ℂ)
  have hangle : Continuous (fun q : Four => gamma P q.1) :=
    (gamma_continuous P).comp continuous_fst
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sin.measurable.comp hangle.measurable)
  have h' : lift E D (U z) =ᵐ[measure a (r s.1)] fun p => g p.2 • lift E D (U v) p := by
    filter_upwards [h] with p hp
    exact hp.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  let A := (insertion S' D j).adjoint
  filter_upwards [of_lift_smul E D hg h', A.coeFn_compLp' (U z), A.coeFn_compLp' (U v)]
    with q hq hz hv
  change A.compLp (U z) q = Real.sin (gamma P q.1) • A.compLp (U v) q
  rw [hz, hv, hq, map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

end QG.Scalar.Microscopic.PhysicalFrozenChart
