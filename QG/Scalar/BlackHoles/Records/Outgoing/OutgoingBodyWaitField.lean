import QG.Scalar.BlackHoles.Records.Outgoing.BodyToReceiptSeam
import QG.Scalar.BlackHoles.Records.Outgoing.PrepinEndpoint
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

/-! Field-only continuation on the original outgoing table graph. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven
open private pair_hasDerivAt from QG.Scalar.BlackHoles.Records.Histories.PoweredBlankEntrance
open private prepinHousingFree from QG.Scalar.BlackHoles.Records.Outgoing.PrepinEndpoint
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The outgoing product column evolves with the sum of the original
travelling and binding graph values. Those are provided by the second
price row, even when the date is retimed by a nonzero offset. -/
theorem installedBodyLeaving_pair_hasDerivAt (V : Run Q r) (q ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    ∃ D F',
      Graph V.commands.row.travelling.operator (Q.load.O u) D ∧
      Graph V.commands.row.binding.operator (V.commands.row.body (Q.load.phaseAt ρ v)) F' ∧
      let S := Q.load.frame.divide
      let w := V.commands.row.travelling.bounded (forward 1 (q - ρ - loadTime R)) (Q.load.O u)
      let z := V.commands.row.bodyAt q ρ v
      let Dq := V.commands.row.travelling.bounded (forward 1 (q - ρ - loadTime R)) D
      let Fq := V.commands.row.binding.bounded (forward 1 (q - loadTime R)) F'
      HasDerivAt (fun s => V.commands.row.leaving s ρ (Q.load.split.pair u v))
        (-Complex.I • x.J (S.pair w Fq + S.pair Dq z)) q := by
  obtain ⟨F', D, _, hF, hD, _⟩ := V.commands.row.outgoingBinding u (Q.load.phaseAt ρ v)
  refine ⟨D, F', hD, hF, ?_⟩
  let S := Q.load.frame.divide
  let g (s : ℝ) := V.commands.row.travelling.bounded (forward 1 (s - ρ - loadTime R)) (Q.load.O u)
  let z (s : ℝ) := V.commands.row.bodyAt s ρ v
  let Dq := V.commands.row.travelling.bounded (forward 1 (q - ρ - loadTime R)) D
  let Fq := V.commands.row.binding.bounded (forward 1 (q - loadTime R)) F'
  have hg : HasDerivAt g (-Complex.I • Dq) q := by
    have hs := (spectral_forward_hasDerivAt V.commands.row.travelling hD (q - ρ - loadTime R)).scomp q
      (((hasDerivAt_id' q).sub_const ρ).sub_const (loadTime R))
    simpa only [g, Dq, Function.comp_def, one_smul] using hs
  have hz : HasDerivAt z (-Complex.I • Fq) q := by
    have hs := (spectral_forward_hasDerivAt V.commands.row.binding hF (q - loadTime R)).scomp q
      ((hasDerivAt_id' q).sub_const (loadTime R))
    simpa only [z, Fq, V.commands.row.phase, Function.comp_def, one_smul] using hs
  have hd := (x.J.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    q (pair_hasDerivAt S hg hz)
  change HasDerivAt (fun s => x.J (S.pair (g s) (z s)))
    (x.J (S.pair (g q) (-Complex.I • Fq) + S.pair (-Complex.I • Dq) (z q))) q at hd
  have hm₁ := (pairWith (swapLegs S) (g q)).map_smul (-Complex.I) Fq
  have hm₂ := (pairWith S (z q)).map_smul (-Complex.I) Dq
  change S.pair (g q) (-Complex.I • Fq) = -Complex.I • S.pair (g q) Fq at hm₁
  change S.pair (-Complex.I • Dq) (z q) = -Complex.I • S.pair Dq (z q) at hm₂
  rw [hm₁, hm₂, ← smul_add, map_smul] at hd
  simpa only [V.commands.row.leavingAction, S, g, z, Dq, Fq] using hd

/-- On a whole coherent field column, the installed free group differs
from the outgoing path by the applied bare-to-table graph error times
elapsed time. The graph comparison is required only on the wait. -/
theorem outgoingBody_field_wait_of_table (path image : ℝ → x.H.E) {a b E : ℝ}
    (hab : a ≤ b)
    (hpath : ∀ q ∈ Icc a b, HasDerivAt (fun s => x.J (path s)) (-Complex.I • x.J (image q)) q)
    (hrow : ∀ q ∈ Icc a b, M.P false (path q) = path q ∧ Graph M.table.operator (path q) (image q))
    (hcompare : ∀ q ∈ Icc a b, M.P false (path q) = path q → Graph M.table.operator (path q) (image q) →
      ∃ e, Graph (housingMassSpectrum x).operator (x.J (path q)) (x.J (image q) + e) ∧ ‖e‖ ≤ E) :
    ‖x.wait (c.length * (b - a)) (x.J (path a)) - x.J (path b)‖ ≤ (b - a) * E := by
  let S := housingMassSpectrum x
  let U (s : ℝ) := QG.Oscillator.waitUnitary 1 S (b - s)
  let W (s : ℝ) := U s (x.J (path s))
  have hd (q : ℝ) (hq : q ∈ Icc a b) : ∃ e, HasDerivAt W e q ∧ ‖e‖ ≤ E := by
    obtain ⟨e, he, hn⟩ := hcompare q hq (hrow q hq).1 (hrow q hq).2
    have hf := (spectral_forward_hasDerivAt S he (b - q)).scomp q ((hasDerivAt_id' q).const_sub b)
    change HasDerivAt (fun s => U s (x.J (path q)))
      ((-1 : ℝ) • (-Complex.I • U q (x.J (image q) + e))) q at hf
    have hu (y : x.H.E) : ContinuousAt (fun s => U s y) q := by
      have hcont : Continuous (fun s => S.bounded (forward 1 s) y) :=
        QG.Spectral.continuousBoundedOrbit S y (by unfold Function.uncurry forward; fun_prop) zero_le_one
          (fun t e => (forwardNorm 1 t e).le)
      exact (hcont.comp (continuous_const.sub continuous_id)).continuousAt
    have hh := response_moving_clock_deriv U hu (hpath q hq) hf
    refine ⟨Complex.I • U q e, ?_, ?_⟩
    · have hm := (U q).map_smul (-Complex.I) (x.J (image q))
      change U q (-Complex.I • x.J (image q)) = -Complex.I • U q (x.J (image q)) at hm
      rw [hm] at hh
      convert hh using 1
      simp only [neg_smul, one_smul, map_add, smul_add]
      abel
    · simpa only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] using hn
  have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun q => if hq : q ∈ Icc a b then (hd q hq).choose else 0)
    (fun q hq => by simpa only [dite_eq_left hq] using (hd q hq).choose_spec.1.hasDerivWithinAt)
    (fun q hq => by simpa only [dite_eq_left hq] using (hd q hq).choose_spec.2)
    ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  change ‖S.bounded (forward 1 (b - a)) (x.J (path a)) -
    S.bounded (forward 1 (b - b)) (x.J (path b))‖ ≤ E * ‖a - b‖ at hnorm
  rw [← prepinHousingFree, sub_self, forwardWave, neg_zero, zero_div, waveZero, boundedOne,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, mul_comm E] at hnorm
  exact hnorm

end QG.Scalar.Records
