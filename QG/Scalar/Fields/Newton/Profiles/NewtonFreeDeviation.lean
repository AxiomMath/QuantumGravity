import QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph
import QG.Scalar.Fields.Transfers.MovingEnergyDilation

/-! Centered free-energy moments of the scaled displaced column. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private movingEnergyCore_isGraphCore from QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph

set_option autoImplicit false

/-- The centered free-energy moment of the scaled displacement is bounded
on the full incident order-`m` energy domain, uniformly over `L ≥ 1`. -/
theorem newton_free_moment {c : Constants} {H : Hilbert} (S : Sectors H) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power m) v z →
      let u := S.scaling L (S.displacement (L • f) v)
      let a := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
      ∃ y, Graph ((S.fock c.hbar).energy.mult fun e => ((e - L * a : ℝ) : ℂ)^m) u y ∧
        ‖y‖ ≤ (1 + C * normAmp (weightAmp (labelWeight (m + 1)) f))^m * ‖z‖ := by
  obtain ⟨C, hC, hAdd⟩ := QG.Scalar.Integration.RegisteredQuiet.additive_power (c := c) S
    (κ := 1) zero_le_one m
  refine ⟨C, hC, ?_⟩
  intro L hL f hf hfW v z hz u a
  let E := (S.fock c.hbar).energy
  let w (k : Space3) := c.hbar * ‖k‖
  have hw : Measurable w := by unfold w; fun_prop
  have hW (k : Space3) : |w k| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))]
  let A := (sharpAdditiveObservable w hw).spectral S
  let D := S.displacement (L • f)
  let g (t : ℝ) : ℂ := ((t / L - L * a : ℝ) : ℂ)^m
  have hg : Measurable g := ((measurable_id.div_const L).sub_const _).complex_ofReal.pow_const m
  let M := (1 + C * normAmp (weightAmp (labelWeight (m + 1)) f))^m
  have hM : 0 ≤ M := pow_nonneg (add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _))) m
  obtain ⟨x, hx, hxNorm⟩ : ∃ x, Graph (A.mult g) (D v) x ∧ ‖x‖ ≤ M * ‖z‖ := by
    apply extendGraphBound (movingEnergyCore_isGraphCore E m) (multClosed A hg)
      (unitaryOp D) hM ?_ hz
    intro v' hv' z' hz'
    exact hAdd hw hW hL hf hfW hv' hz'
  have hxEnergy : Graph (E.mult g) (D v) x := by
    apply (S.energy_graph hg (D v) x).mpr
    intro n
    filter_upwards [((sharpAdditiveObservable w hw).spectral_graph S hg (D v) x).mp hx n]
      with k hk
    simpa only [freeTotal_time, sharpAdditiveObservable, w] using hk
  let U := S.scaling L
  let q (t : ℝ) := L * t
  have hq : Measurable q := measurable_const.mul measurable_id
  let B := (marginal E hq).spectral
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLaw (v' : H.E) : E.law (U.symm v') = B.law v' :=
    moving_free_energy_dilation_law c S hLpos v'
  have hScaled : Graph (B.mult g) u (U x) := by
    apply (transferGraph (B := B) (L := E) (U := U.symm) hLaw hg u (U x)).mpr
    change Graph (E.mult g) (U.symm (U (D v))) (U.symm (U x))
    simpa only [U.symm_apply_apply] using hxEnergy
  have hSymbol : g ∘ q = fun t => ((t - L * a : ℝ) : ℂ)^m := by
    funext t
    change ((L * t / L - L * a : ℝ) : ℂ)^m = ((t - L * a : ℝ) : ℂ)^m
    rw [mul_comm L t, mul_div_cancel_right₀ _ hLpos.ne']
  refine ⟨U x, hSymbol ▸ (marginalGraph E hq hg u (U x)).mp hScaled, ?_⟩
  rw [U.norm_map]
  exact hxNorm

/-- The first moment gives the full free-energy graph with the indicated
real scalar center on the same incident order-one domain. -/
theorem newton_free_deviation {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 1) v z →
      let u := S.scaling L (S.displacement (L • f) v)
      let a := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
      ∃ y, Graph (S.fock c.hbar).energy.operator u y ∧
        ‖y - (L * a) • u‖ ≤ (1 + C * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖ := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S 1
  refine ⟨C, hC, ?_⟩
  intro L hL f hf hfW v z hz u a
  let E := (S.fock c.hbar).energy
  let b (t : ℝ) : ℂ := (t - L * a : ℝ)
  have hb : Measurable b := (measurable_id.sub_const _).complex_ofReal
  have hzOne : Graph (E.power ((1 : ℕ) : ℝ)) v z := by
    simpa only [Nat.cast_one] using hz
  obtain ⟨x, hx, hxNorm⟩ :
      ∃ x, Graph (E.mult b) u x ∧
        ‖x‖ ≤ (1 + C * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖ := by
    simpa only [E, b, u, a, pow_one, Nat.reduceAdd] using hMoment hL hf hfW hzOne
  have hFreq : b + (fun _ => ((L * a : ℝ) : ℂ)) = freq := by
    funext t
    change ((t - L * a : ℝ) : ℂ) + ((L * a : ℝ) : ℂ) = (t : ℂ)
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hEnergy := graphAdd hb measurable_const hx (graphConst E u ((L * a : ℝ) : ℂ))
  rw [hFreq, Complex.coe_smul] at hEnergy
  refine ⟨x + (L * a) • u, hEnergy, ?_⟩
  rwa [add_sub_cancel_right]

end QG.Scalar.Fields
