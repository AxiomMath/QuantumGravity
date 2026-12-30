import QG.Scalar.Measurements.Area.Resolvent.AreaExteriorWeylBudget
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleIntervalCommutant

/-! The two quantitative columns of the actual exterior upper resolvent test. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Boson QG.Canonical.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private ordinaryExterior_continuous dilate_sub from QG.Scalar.Measurements.Area.Resolvent.AreaExteriorWeylBudget
open private areaWeyl_inverse areaOrdinaryWeyl_carried_mul from QG.Scalar.Measurements.Area.Resolvent.AreaWeylTrialColumns

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The original reflected orbit gives one upper trial in the full
selected-species interval commutant. Both columns are compared with the
ordinary displacement carried by the same field identification. -/
theorem areaExteriorMonopoleOrbit_dual_columns (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) (hJ : x.J S.vac = S.vac)
    (w : Field x) (B : FlatInverse e H I) (species : Set Species)
    {q : ℝ → ℝ} {R : ℝ} (hq : ContDiff ℝ ∞ q) (hR : ∀ u, R < |u| → q u = 0) :
    ∃ C > 0, ∀ L ≥ 1, ∀ s > 0,
      let g := dilate L (areaInteriorMonopoleOrbit B q 0)
      let f := fun t => dilate L (areaExteriorMonopoleOrbit c H I q t)
      let v := w.W g x.o
      let v₀ := areaOrdinaryWeyl (x := x) x.J g x.o
      ∃ Y Q : Op x.H, Y ∈ commutant (intervalAlgebra w B species L) ∧
        ‖Y‖ ≤ Real.sqrt s / 2 ∧
        (∀ u, Q u = ∫ t, areaScalarDualKernel s t • areaOrdinaryWeyl (x := x) x.J (f t) u) ∧
        ‖(v - Y x.o) - (v₀ - Q x.o)‖ ≤ (1 + Real.sqrt s) * (C * L ^ (-1/48 : ℝ)) ∧
        ‖(↑(Real.sqrt s)⁻¹ : ℂ) • (Y.adjoint v - Q.adjoint v₀)‖ ≤ C * L ^ (-1/48 : ℝ) := by
  let g₀ := areaInteriorMonopoleOrbit B q 0
  let f₀ := areaExteriorMonopoleOrbit c H I q
  have hg := (areaInteriorMonopoleOrbit_domain B hq hR 0).2
  have hq₁ : ContDiff ℝ 1 q := hq.of_le (by simp)
  obtain ⟨C, hC, hBounds⟩ := areaExteriorMonopoleOrbit_weyl_budget A S b hx hJ w H I hq₁ hR g₀ hg.1 hg.2
  refine ⟨C, hC, fun L hL s hs => ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let f := fun t => dilate L (f₀ t)
  let g := dilate L g₀
  let v := w.W g x.o
  let v₀ := areaOrdinaryWeyl (x := x) x.J g x.o
  let ε := C * L ^ (-1/48 : ℝ)
  have hf₀ (t : ℝ) : Amplitude (f₀ t) := (areaExteriorMonopoleOrbit_domain c H I hq₁ hR t).1
  have hf (t : ℝ) : Amplitude (f t) := dilate_valid hL₀ (hf₀ t)
  have hW (u : x.H.E) : AEStronglyMeasurable (fun t => w.W (f t) u) volume :=
    (areaExteriorMonopoleOrbit_Weyl_continuous w hL₀ hq₁ hR u).aestronglyMeasurable
  have hc : Continuous fun t => ampLp (f₀ t) :=
    areaExteriorMonopoleOrbit_continuous c H I hq₁ hR
  have hD (u : x.H.E) : AEStronglyMeasurable (fun t => areaOrdinaryWeyl (x := x) x.J (f t) u) volume :=
    (ordinaryExterior_continuous A S b hx hL₀ f₀ hf₀ hc u).aestronglyMeasurable
  have hc' : Continuous fun t => ampLp (-f₀ t) := by
    have h : Continuous fun t => -ampLp (f₀ t) := hc.neg
    convert h using 1
    exact funext fun t => ampLp_neg (hf₀ t)
  have hd (t : ℝ) : -f t = dilate L (-f₀ t) := by
    simpa only [zero_sub, show dilate L (0 : Amp) = 0 by ext k i; simp [dilate]]
      using (dilate_sub L 0 (f₀ t)).symm
  have hWa : AEStronglyMeasurable (fun t => (w.W (f t)).symm v) volume := by
    simp_rw [areaWeyl_inverse w.W (fun hf hg => fixed_mark_weyl w hf hg) (hf _), hd]
    exact (areaExteriorWeyl_strong_continuous w hL₀ _ (fun t => amplitude_neg (hf₀ t)) hc' v).aestronglyMeasurable
  have hDa : AEStronglyMeasurable (fun t => (areaOrdinaryWeyl (x := x) x.J (f t)).symm v₀) volume := by
    simp_rw [areaWeyl_inverse (areaOrdinaryWeyl (x := x) x.J)
      (fun hf hg => areaOrdinaryWeyl_carried_mul (x := x) x.J hf hg) (hf _), hd]
    exact (ordinaryExterior_continuous A S b hx hL₀ _ (fun t => amplitude_neg (hf₀ t)) hc' v₀).aestronglyMeasurable
  let Y := areaScalarWeylTrial w.W f hW s
  let Q := areaScalarWeylTrial (areaOrdinaryWeyl (x := x) x.J) f hD s
  have hBudget := hBounds L hL
  have hclose := areaScalarDual_column_bounds w x.J f g hf (dilate_valid hL₀ hg.1) hs
    hW hD hWa hDa hBudget.1 hBudget.2.1 hBudget.2.2
  obtain ⟨Y', hmem, hnorm, hcol⟩ := areaExteriorMonopoleOrbit_full_weighted_trial w B species hL₀ hq₁ hR s
  have hY : Y = Y' := by
    ext u
    exact (hcol u).symm
  refine ⟨Y, Q, hY ▸ hmem, hY ▸ hnorm, fun _ => rfl, ?_, ?_⟩
  · exact hclose.1.trans_eq (by change ε + Real.sqrt s * ε = _; ring)
  · simpa only [smul_sub] using hclose.2

end QG.Scalar.Laboratory
