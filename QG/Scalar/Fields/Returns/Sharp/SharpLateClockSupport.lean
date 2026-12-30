import QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEnclosure

/-! Full late-clock exclusion in the source coordinates of the original
placement. The support condition is the hard-leg fraction from Volume I,
`The carrier, recoil and the second energy` and `The extended range and
the operator domain`. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

/-- The inverse placement of the whole two-sided late block retains a
leg carrying at least the prescribed fraction of its ordinary energy.
The quantifier includes the original and both added multiplicities. -/
def LateClockSourceSupport (d : Canonical.BH.HighClock x f J) (fraction : ℝ) : Prop :=
  ∀ j ≥ d.s.floor, ∀ u : (d.H j).E,
    QG.Canonical.BodyPlacement.Supported x
      (f.placement.symm (d.put j
        ((d.join j).right.pull (d.line.X.P {z | 3 * Δ d.s j < |z|}) u)))
      (fun _ k _ => ∃ i, fraction * Body.energy c k ≤ frequency c (k i))

variable {w : Field x} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T}

/-- A binding-fixed packet with an absolute frequency ceiling below the
hard fraction of its energy floor is orthogonal to every old late head. -/
theorem sharp_late_zero_of_source_support {fraction d cap : ℝ} (hfrac : 0 < fraction)
    (hgap : cap < fraction * d) (hLate : LateClockSourceSupport B.clock fraction)
    {v : x.H.E} (hbinding : f.binding v = v)
    (hv : QG.Canonical.BodyPlacement.Supported x v
      (fun _ k _ => d ≤ Body.energy c k ∧ ∀ i, frequency c (k i) ≤ cap)) :
    ∀ j, D.Q j v = 0 := by
  intro j
  by_cases hj : B.clock.s.floor ≤ j
  · apply projection_annihilates_of_inner (D.late j)
    rw [D.fullLate, QG.Canonical.LateRanges.lateBlock, ite_eq_left hj]
    let u := (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))
    let y := f.placement.symm (B.clock.put j ((B.clock.join j).right.pull
      (B.clock.line.X.P {z | 3 * Δ B.clock.s j < |z|}) u))
    change ⟪v, f.binding.symm y⟫_ℂ = 0
    rw [← f.binding.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hbinding]
    apply inner_eq_zero_of_wave_disjoint
    intro n
    filter_upwards [hv n, hLate j hj u n] with k hk hy σ hσ
    by_contra hne
    obtain ⟨i, hi⟩ := hy σ hne
    exact hgap.not_ge (((mul_le_mul_of_nonneg_left (hk σ hσ).1 hfrac.le).trans hi).trans
      ((hk σ hσ).2 i))
  · rw [D.fullLate, QG.Canonical.LateRanges.lateBlock, ite_eq_right hj]

/-- The exact spectral projector onto the positive finite annular count
inherits the same separation whenever its retained sectors satisfy the
packet bounds. The statement applies to either spin on the annulus. -/
theorem sharp_late_zero_of_band_count {fraction d cap : ℝ} (hfrac : 0 < fraction)
    (hgap : cap < fraction * d) (hLate : LateClockSourceSupport B.clock fraction)
    {V : Set Space3} (hV : MeasurableSet V) (K : ℕ) (u : x.H.E)
    (hu : QG.Canonical.BodyPlacement.Supported x u
      (fun _ k _ => d ≤ Body.energy c k ∧ ∀ i, frequency c (k i) ≤ cap)) :
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K : ℝ)) u
    f.binding y = y → ∀ j, D.Q j y = 0 := by
  intro S y hbinding
  apply sharp_late_zero_of_source_support hfrac hgap hLate hbinding
  intro n
  filter_upwards [sharpBandCount_event_support S hV K u n, hu n] with k hk hu' σ hσ
  exact hu' σ (hk σ hσ).1

end QG.Scalar.Fields
