import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSeparation
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenu

/-! Finite detector menus from totally bounded sets of reference columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields

set_option autoImplicit false

/-- At sufficiently large `B`, a finite menu of unit detectors supported
in the band reads every eligible displacement near the reference set. -/
theorem broad_quantum_modes :
    ∀ᶠ B : ℝ in atTop, ∀ {V : Set Space3} (hV : MeasurableSet V)
      {A : Set completedHilbert.E}, TotallyBounded A → ∃ E : Finset Amp,
        (∀ e ∈ E, Amplitude e ∧ pairAmp e e = 1 ∧ ∀ᵐ k ∂volume, k ∉ V → e k = 0) ∧
        ∀ {f : Amp}, Amplitude f → 4*B^(9/10 : ℝ) ≤ normAmp (V.indicator f) →
          ∀ {v : completedHilbert.E}, 3/4 ≤ ‖v‖ → ‖v‖ ≤ 2 → ∀ {m : ℕ},
          (m : ℝ) ≤ B^(3/2 : ℝ) →
          ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (m : ℝ)) v = v →
          (∃ z ∈ A, ‖z - completedSectors.displacement f v‖ ≤ 1/16) →
          ∃ e ∈ E, B^(9/10 : ℝ) ≤ |(pairAmp f e).re| := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_separation] with B hB hSeparate
  intro V hV A hA
  let Fits (z : completedHilbert.E) (f : Amp) (v : completedHilbert.E) (m : ℕ) : Prop :=
    Amplitude f ∧ 4*B^(9/10 : ℝ) ≤ normAmp (V.indicator f) ∧ 3/4 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ∧
      (m : ℝ) ≤ B^(3/2 : ℝ) ∧
      ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (m : ℝ)) v = v ∧
      ‖z - completedSectors.displacement f v‖ ≤ 1/16
  let A' : Set completedHilbert.E := {z ∈ A | ∃ f v m, Fits z f v m}
  have hA' : TotallyBounded A' := hA.subset fun _ hz => hz.1
  obtain ⟨T, hTA, hT, hCover⟩ := Metric.finite_approx_of_totallyBounded hA' (1/8) (by norm_num)
  have hCentre (x : T) : ∃ f v m, Fits x.val f v m := (hTA x.property).2
  choose g w n hFits using hCentre
  let : Finite T := hT.to_subtype
  let C : Set RealFrameAmbient := range fun x : T => ampLp (g x)
  have hC : TotallyBounded C := (finite_range fun x : T => ampLp (g x)).totallyBounded
  have hMargin : 0 < 2*B^(9/10 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _)
  obtain ⟨E, hE, hRead⟩ := broad_compact_modes hV hC hMargin
  refine ⟨E, hE, ?_⟩
  intro f hf hfMass v hvLower hvUpper m hm hvBand hReference
  obtain ⟨z, hzA, hzNear⟩ := hReference
  have hz : z ∈ A' := ⟨hzA, f, v, m, hf, hfMass, hvLower, hvUpper, hm, hvBand, hzNear⟩
  obtain ⟨t, ht, htNear⟩ := mem_iUnion₂.mp (hCover hz)
  let x : T := ⟨t, ht⟩
  obtain ⟨hg, hgMass, hwLower, _, hn, hwBand, hwNear⟩ := hFits x
  obtain ⟨e, he, heRead⟩ := hRead (g x) hg (mem_range_self x)
    (by linarith only [hgMass])
  let u := completedSectors.displacement f v
  let y := completedSectors.displacement (g x) (w x)
  have huz : dist u z ≤ 1/16 := by
    rw [dist_comm, dist_eq_norm]
    exact hzNear
  have hzt : dist z t < 1/8 := Metric.mem_ball.mp htNear
  have hty : dist t y ≤ 1/16 := by
    rw [dist_eq_norm]
    exact hwNear
  have hNear : ‖u - y‖ ≤ 1/2 := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle u z y, dist_triangle z t y, huz, hzt, hty]
  obtain ⟨heAmp, heUnit, heBand⟩ := hE e he
  have hDiff := hSeparate hV hm hn hf hg heAmp heUnit heBand hvUpper hwLower hvBand hwBand hNear
  have hAbs : |(pairAmp (g x) e).re| - |(pairAmp f e).re| ≤ B^(7/8 : ℝ) :=
    (abs_sub_abs_le_abs_sub _ _).trans (by simpa only [abs_sub_comm] using hDiff)
  have hPower : B^(7/8 : ℝ) ≤ B^(9/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  exact ⟨e, he, by linarith only [heRead, hAbs, hPower]⟩

end QG.Scalar.Dynamics.Radiation
