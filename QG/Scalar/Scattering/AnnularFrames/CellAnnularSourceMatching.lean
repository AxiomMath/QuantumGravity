import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedReference
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

/-! Matching the annular source leg on the original free Fock realization. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The installed squared dyadic partition bounds every value of its profile. -/
theorem annularProfile_abs_le_one (W : AnnularProfile) (t : ℝ) : |W.χ t| ≤ 1 := by
  by_cases ht : W.χ t = 0
  · simp [ht]
  have hsmall := (W.dyadicSupport (subset_tsupport _ ht)).1
  let i := W.firstLayer + 2
  let a : ℝ := (2 : ℝ)^i
  have ha : 0 < a := by dsimp [a]; positivity
  have hE : (2 : ℝ)^(W.firstLayer + 1) ≤ t * a := by
    change (2 : ℝ)^(W.firstLayer + 1) ≤ t * (2 : ℝ)^(W.firstLayer + 1 + 1)
    rw [pow_succ (2 : ℝ) (W.firstLayer + 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le)
      (by positivity : 0 ≤ (2 : ℝ)^(W.firstLayer + 1))]
  let b (k : ℕ) := (if W.firstLayer ≤ k then W.χ ((t * a) / (2 : ℝ)^k) else 0)^2
  have hsum : (∑' k, b k) = 1 := W.squares (t * a) hE
  have hS : Summable b := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hsum
    exact zero_ne_one hsum
  have hval : b i = (W.χ t)^2 := by
    have hi : W.firstLayer ≤ i := by dsimp [i]; omega
    change (if W.firstLayer ≤ i then W.χ (t * a / a) else 0)^2 = _
    rw [ite_eq_left hi, mul_div_cancel_right₀ _ ha.ne']
  have h := hS.le_tsum i (fun _ _ => sq_nonneg _)
  rw [hval, hsum, ← sq_abs] at h
  exact le_of_sq_le_sq (by simpa only [one_pow] using h) zero_le_one

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
  (F : Data x M X) (ϑ : Cutoff)

private theorem frame_mass_pos : 0 < F.massFloor :=
  M.low.trans F.massAboveThreshold

/-- Use the frame's own annuli, energy threshold and mass floor on the
explicit physical chart. -/
def physicalSourceInjection : Injection x F.massFloor F.high :=
  physicalAnnularInjection x ϑ (frame_mass_pos F) F.high F.injection.profile 1
    (annularProfile_abs_le_one F.injection.profile) F.injection.starts

local notation "K" => physicalVelocityChart x ϑ (frame_mass_pos F)
local notation "J₀" => physicalSourceInjection F ϑ
local notation "W" => F.injection.profile

private theorem sourceCut_source (v : x.H.E) :
    sourceCut x F.massFloor F.high (F.Qa v) = F.Qa v := by
  change (massCut x F.massFloor * (upperCut x F.high * F.Qa)) v = _
  rw [F.sourceHigh, F.sourceMass]

private theorem injection_source_threeCut (J : Injection x F.massFloor F.high) (v : x.H.E) :
    threeCut x F.massFloor (J.map (F.Qa v)) = J.map (F.Qa v) := by
  have hQ : massCut x F.massFloor (F.Qa v) = F.Qa v := DFunLike.congr_fun F.sourceMass v
  have hM : massCut x F.massFloor (J.map (F.Qa v)) = J.map (F.Qa v) := by
    have h := DFunLike.congr_fun (J.charge _ (massEvent_measurable (c := c) F.massFloor)).eq.symm (F.Qa v)
    exact h.trans (congrArg J.map hQ)
  change numberAt x 3 (massCut x F.massFloor (J.map (F.Qa v))) = _
  rw [hM]
  exact DFunLike.congr_fun J.three (F.Qa v)

private theorem installed_chart_source (v : x.H.E) :
    F.injection.chart (F.Jw v) =
      spectralSection x F.massFloor F.high W 1 (annularProfile_abs_le_one W) F.injection.starts v := by
  apply Lp.ext
  filter_upwards [F.injection.weighted v, spectralSection_ae x F.massFloor F.high W 1
    (annularProfile_abs_le_one W) F.injection.starts v] with u hu hs
  exact hu.trans hs.symm

private theorem physical_chart_source (v : x.H.E) :
    (K).chart ((J₀).map v) =
      spectralSection x F.massFloor F.high W 1 (annularProfile_abs_le_one W) F.injection.starts v :=
  chart_value (K) F.high W 1 (annularProfile_abs_le_one W) F.injection.starts v

/-- The source equality is equivalent to equality of the installed and
physical chart on the active range alone. -/
theorem sourceInjection_eq_iff_activeCharts :
    F.Jw * F.Qa = (J₀).map * F.Qa ↔
      (K).chart.comp F.Pa = F.injection.chart.comp F.Pa := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have hv : F.Pa v = F.Jw (F.Qa (F.Jw.adjoint v)) := DFunLike.congr_fun F.activeRange v
    change (K).chart (F.Pa v) = F.injection.chart (F.Pa v)
    rw [hv]
    calc
      _ = (K).chart ((J₀).map (F.Qa (F.Jw.adjoint v))) :=
        congrArg (K).chart (DFunLike.congr_fun h (F.Jw.adjoint v))
      _ = _ := (physical_chart_source F ϑ _).trans (installed_chart_source F _).symm
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    apply chart_eq_of_fixed (K) (injection_source_threeCut F F.injection v)
      (injection_source_threeCut F (J₀) v)
    have hp : F.Pa (F.Jw (F.Qa v)) = F.Jw (F.Qa v) := DFunLike.congr_fun F.image_source v
    have hc := DFunLike.congr_fun h (F.Jw (F.Qa v))
    change (K).chart (F.Pa (F.Jw (F.Qa v))) = F.injection.chart (F.Pa (F.Jw (F.Qa v))) at hc
    rw [hp] at hc
    exact hc.trans ((installed_chart_source F _).trans (physical_chart_source F ϑ _).symm)

private theorem source_hasSum_cells (v : x.H.E) :
    HasSum (fun j => F.Qa (cellProjection x M j v)) (F.Qa v) := by
  let E := Ici (c.mass * M.B)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hsub : highEvent (c := c) F.high ⊆ E := by
    intro e he
    change c.mass * M.B ≤ e
    have h : M.B * c.mass ≤ e := (le_div_iff₀ hm).mp (F.highAboveThreshold.le.trans he)
    simpa only [mul_comm c.mass] using h
  have hOp : x.F.energy.P E * upperCut x F.high = upperCut x F.high := by
    change x.F.energy.P E * x.F.energy.P (highEvent (c := c) F.high) = _
    rw [← x.F.energy.inter _ _ measurableSet_Ici (highEvent_measurable (c := c) F.high),
      inter_eq_right.mpr hsub]
    rfl
  have hhigh : upperCut x F.high (F.Qa v) = F.Qa v := DFunLike.congr_fun F.sourceHigh v
  have hfixed : x.F.energy.P E (F.Qa v) = F.Qa v :=
    (congrArg (x.F.energy.P E) hhigh.symm).trans ((DFunLike.congr_fun hOp (F.Qa v)).trans hhigh)
  have hsum := x.F.energy.add (UpperClock.cellEvent c M) (UpperClock.cellEvent_measurable c M)
    (UpperClock.cellEvent_pairwiseDisjoint c M) (F.Qa v)
  rw [UpperClock.iUnion_cellEvent c M, hfixed] at hsum
  exact hsum.congr_fun fun j => DFunLike.congr_fun (F.cells j).1.eq v

private theorem source_eq_of_cells
    (h : ∀ j v, F.swap (F.Qa (cellProjection x M j v)) = (J₀).map (F.Qa (cellProjection x M j v))) :
    F.Jw * F.Qa = (J₀).map * F.Qa := by
  apply ContinuousLinearMap.ext
  intro v
  have hsum := source_hasSum_cells F v
  have hs : HasSum (fun j => (J₀).map (F.Qa (cellProjection x M j v))) (F.Jw (F.Qa v)) :=
    (hsum.mapL F.Jw).congr_fun (fun j => (h j v).symm.trans (F.swap_source (cellProjection x M j v)))
  exact hs.unique (hsum.mapL (J₀).map)

/-- It is sufficient and necessary to check the literal spectral weight of
the installed swapped packet in the physical chart on each upper cell. -/
theorem sourceInjection_eq_iff_cellWeights :
    F.Jw * F.Qa = (J₀).map * F.Qa ↔
      ∀ j v, ∀ᵐ u ∂velocityMeasure,
        (K).chart (F.swap (F.Qa (cellProjection x M j v))) u =
          x.F.energy.bounded (fun e => ((W).atEnergy (e / c.mass) u : ℂ))
            (F.Qa (cellProjection x M j v)) := by
  constructor
  · intro hm j v
    let z := F.Qa (cellProjection x M j v)
    have h := DFunLike.congr_fun hm (cellProjection x M j v)
    change F.Jw z = (J₀).map z at h
    have hs := spectralSection_ae x F.massFloor F.high W 1
      (annularProfile_abs_le_one W) F.injection.starts z
    have hz : sourceCut x F.massFloor F.high z = z := sourceCut_source F _
    rw [hz] at hs
    change ∀ᵐ u ∂velocityMeasure, (K).chart (F.swap z) u = _
    rw [F.swap_source, h, physical_chart_source F ϑ]
    exact hs
  · intro hw
    apply source_eq_of_cells F ϑ
    intro j v
    rw [F.swap_source]
    apply chart_eq_of_fixed (K) (injection_source_threeCut F F.injection _)
      (injection_source_threeCut F (J₀) _)
    rw [physical_chart_source F ϑ]
    have hs := spectralSection_ae x F.massFloor F.high W 1
      (annularProfile_abs_le_one W) F.injection.starts (F.Qa (cellProjection x M j v))
    have h := hw j v
    rw [F.swap_source] at h
    rw [sourceCut_source F] at hs
    apply Lp.ext
    filter_upwards [h, hs] with u hu hsu
    exact hu.trans hsu.symm

/-- Once the source map is matched, the same frame admits the physical
injection. Its active projection and both legs of the swap are preserved. -/
def installPhysicalSourceInjection (h : F.Jw * F.Qa = (J₀).map * F.Qa) : Data x M X := by
  have hAdj : F.Qa * F.Jw.adjoint = F.Qa * (J₀).map.adjoint := by
    have hh := congrArg star h
    rw [star_mul, star_mul, F.sourceProjection.1.star_eq] at hh
    exact hh
  have hRange : F.Pa = (J₀).map * F.Qa * (J₀).map.adjoint := by
    calc
      _ = F.Jw * F.Qa * F.Jw.adjoint := F.activeRange
      _ = F.Jw * (F.Qa * F.Jw.adjoint) := mul_assoc _ _ _
      _ = F.Jw * (F.Qa * (J₀).map.adjoint) := congrArg (F.Jw * ·) hAdj
      _ = _ := by rw [← mul_assoc, h]
  have hMetric : (J₀).map.adjoint * (J₀).map * F.Qa = F.Qa := by
    rw [(J₀).metric, mul_assoc, F.sourceHigh, F.sourceMass]
  have hActive : (J₀).map.adjoint * F.Pa = F.Jw.adjoint * F.Pa := by
    calc
      _ = ((J₀).map.adjoint * (J₀).map * F.Qa) * (J₀).map.adjoint := by rw [hRange]; simp only [mul_assoc]
      _ = F.Qa * (J₀).map.adjoint := by rw [hMetric]
      _ = _ := hAdj.symm.trans F.adjoint_active.symm
  exact { F with
    injection := J₀
    activeRange := hRange
    exchange := by rw [F.exchange, h, hActive] }

/-- The cell test can be made directly in the installed reference
coordinates because the coefficientwise inverse reference map is isometric. -/
theorem sourceInjection_eq_iff_fittedCells {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) :
    let F := R.upper.frame
    F.Jw * F.Qa = (physicalSourceInjection F R.ϑ).map * F.Qa ↔
      ∀ j v, let z := F.Qa (cellProjection x R.M j v)
        fittedVelocityChart (physicalVelocityChart x R.ϑ (frame_mass_pos F))
            (frameReference R) (F.swap z) =
          annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
            (spectralSection x F.massFloor F.high F.injection.profile 1
              (annularProfile_abs_le_one F.injection.profile) F.injection.starts z) := by
  dsimp only
  let F := R.upper.frame
  constructor
  · intro h j v
    exact fittedFrameExchange_section R (frame_mass_pos F) F.injection.profile 1
      (annularProfile_abs_le_one F.injection.profile) F.injection.starts h
      (cellProjection x R.M j v)
  · intro h
    apply (sourceInjection_eq_iff_cellWeights F R.ϑ).mpr
    intro j v
    let z := F.Qa (cellProjection x R.M j v)
    let T := annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
    let s := spectralSection x F.massFloor F.high F.injection.profile 1
      (annularProfile_abs_le_one F.injection.profile) F.injection.starts z
    have hz := h j v
    change T ((physicalVelocityChart x R.ϑ (frame_mass_pos F)).chart (F.swap z)) = T s at hz
    change ∀ᵐ u ∂velocityMeasure, (physicalVelocityChart x R.ϑ (frame_mass_pos F)).chart
      (F.swap z) u = _
    rw [T.injective hz]
    have hs := spectralSection_ae x F.massFloor F.high F.injection.profile 1
      (annularProfile_abs_le_one F.injection.profile) F.injection.starts z
    have hSource : sourceCut x F.massFloor F.high z = z := sourceCut_source F _
    rwa [hSource] at hs

/-- The source equality can be read on the original radial factor after
pulling back each source packet through the installed reference and pulse. -/
theorem sourceInjection_eq_iff_radialCells {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) :
    let F := R.upper.frame
    F.Jw * F.Qa = (physicalSourceInjection F R.ϑ).map * F.Qa ↔
      ∀ j v, let z := F.Qa (cellProjection x R.M j v)
        fittedVelocityChart (physicalVelocityChart x R.ϑ (frame_mass_pos F)) (frameReference R)
            (f.radial (R.pulse.apply.symm ((frameReference R).symm z))) =
          annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
            (spectralSection x F.massFloor F.high F.injection.profile 1
              (annularProfile_abs_le_one F.injection.profile) F.injection.starts z) := by
  dsimp only
  have hf := sourceInjection_eq_iff_fittedCells R
  dsimp only at hf
  rw [hf]
  constructor
  · intro h j v
    simpa only [radial_preimage_source_cell R j v] using h j v
  · intro h j v
    simpa only [radial_preimage_source_cell R j v] using h j v

end QG.Scalar.Scattering.AnnularFrame
