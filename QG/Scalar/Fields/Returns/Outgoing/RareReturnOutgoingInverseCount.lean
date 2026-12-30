import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighNumber
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
import QG.Cosmology.Canonical.ParticleLaw

/-! Inverse-count gain from the reverse joint graph and a forward energy moment. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

variable {H : Hilbert}

private theorem inverseCount_symbol_borel {q : ℝ} (hq : 0 ≤ q) :
    IsBoundedBorel (fun e : ℝ => (((1 + |e|) ^ (-q) : ℝ) : ℂ)) := by
  refine ⟨by fun_prop, 1, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hq)

private theorem inverseCount_energy_commute (S : Sectors H) (h : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (v : H.E) :
    inversePower (S.fock h).number q (inversePower (S.fock h).energy q v) =
      inversePower (S.fock h).energy q (inversePower (S.fock h).number q v) :=
  wickVertexDyadic_energyShell_commute S h ShellObservable.number
    (inverseCount_symbol_borel hq) (inverseCount_symbol_borel hq) v

private theorem inverseCount_norm_le (A : Spectrum H) (hA : A.nonnegative)
    {q : ℝ} (hq : 0 ≤ q) (v : H.E) : ‖inversePower A q v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using
    (inversePower A q).le_of_opNorm_le (inversePowerAt hA hq).2 v

private theorem inverseCount_closing (S : Sectors H) (h : ℝ) (p : ℕ) (v : H.E) :
    inversePower (S.fock h).number p v = closingInverseNumber S h p v := by
  dsimp only [inversePower, closingInverseNumber]
  have hSym : (fun e : ℝ => (((1 + |e|) ^ (-(p : ℝ)) : ℝ) : ℂ)) =
      closingInverseNumberSymbol p := by
    funext e
    rw [closingInverseNumberSymbol, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hSym]

private theorem inverseCount_norm_mono (A : Spectrum H) {q r : ℝ} (hq : 0 ≤ q)
    (hqr : q ≤ r) (v : H.E) : ‖inversePower A r v‖ ≤ ‖inversePower A q v‖ := by
  let f (s e : ℝ) : ℂ := (((1 + |e|) ^ (-s) : ℝ) : ℂ)
  have hDom : ∀ᵐ e ∂A.law v, ‖f r e‖ ≤ 1 * ‖f q e‖ := by
    refine ae_of_all _ (fun e => ?_)
    simp only [f, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity :
      0 ≤ 1 + |e|) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg hqr)
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (inverseCount_symbol_borel (hq.trans hqr)).1
    (inverseCount_symbol_borel hq).1 (graphBounded A (inverseCount_symbol_borel hq) v)
    zero_le_one hDom
  rw [graphUnique hy (graphBounded A (inverseCount_symbol_borel (hq.trans hqr)) v), one_mul] at hyN
  exact hyN

set_option maxHeartbeats 1500000 in
/-- On the whole carrier, the reverse joint power controls the output
with simultaneous bounded inverse number and inverse energy weights. -/
theorem rareReturn_outgoing_inverse_count_energy_transport (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (U : Unitary H H) (hU : QG.Canonical.DS.jointPowers (S.fock h) U.symm) (p : ℕ) :
    ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧ ∀ v : H.E,
      ‖inversePower (S.fock h).energy q (inversePower (S.fock h).number q (U v))‖ ≤
        C * ‖closingInverseNumber S h p v‖ := by
  obtain ⟨q, C, hq, hC, hp⟩ := hU p (Nat.cast_nonneg p)
  let E := (S.fock h).energy
  let N := (S.fock h).number
  let A := inversePower E q
  let B := inversePower N q
  let G := inversePower N p
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  have hN : N.nonnegative := number_nonnegative _
  have hA : ∀ a b : H.E, ⟪a, A b⟫_ℂ = ⟪A a, b⟫_ℂ := fun a b =>
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inversePowerSelfAdjoint hE hq)) a b).symm
  have hB : ∀ a b : H.E, ⟪a, B b⟫_ℂ = ⟪B a, b⟫_ℂ := fun a b =>
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inversePowerSelfAdjoint hN hq)) a b).symm
  have hG : ∀ a b : H.E, ⟪a, G b⟫_ℂ = ⟪G a, b⟫_ℂ := fun a b =>
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (inversePowerSelfAdjoint hN (Nat.cast_nonneg p))) a b).symm
  refine ⟨q, 2*C, hq, by positivity, fun v => ?_⟩
  let z := A (B (U v))
  have hz (a : H.E) : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ((2*C) * ‖G v‖) := by
    have hn : Graph (N.power q) (B (A a)) (A a) :=
      (inversePowerGraph hN hq _ _).mpr rfl
    have he : Graph (E.power q) (B (A a)) (B a) :=
      (inversePowerGraph hE hq _ _).mpr (inverseCount_energy_commute S h hq a).symm
    obtain ⟨n, e, hn, _, hne⟩ := hp _ _ _ hn he
    have hn' : G n = U.symm (B (A a)) :=
      (inversePowerGraph hN (Nat.cast_nonneg p) _ _).mp hn
    have hnN : ‖n‖ ≤ 2*C*‖a‖ := calc
      _ ≤ ‖n‖ + ‖e‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * (‖A a‖ + ‖B a‖) := hne
      _ ≤ C * (‖a‖ + ‖a‖) := mul_le_mul_of_nonneg_left
        (add_le_add (inverseCount_norm_le E hE hq a) (inverseCount_norm_le N hN hq a)) hC.le
      _ = _ := by ring
    change ‖⟪a, A (B (U v))⟫_ℂ‖ ≤ _
    rw [hA, hB, ← U.apply_symm_apply (B (A a)), U.inner_map_map, ← hn', ← hG]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hnN (norm_nonneg _)).trans_eq (by ring))
  rw [← inverseCount_closing S h p]
  change ‖z‖ ≤ _
  by_cases hz₀ : ‖z‖ = 0
  · rw [hz₀]; positivity
  · have hSq := hz z
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), pow_two] at hSq
    exact le_of_mul_le_mul_left hSq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz₀))

set_option maxHeartbeats 1500000 in
/-- A positive output energy moment removes the inverse energy weight.
The square of the inverse-count norm has a single factor of the input
inverse-count norm. The output order is a fixed integer for each input
order, independent of the state and of any growing spectral cap. -/
theorem rareReturn_outgoing_inverse_count_of_joint_moment (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (U : Unitary H H) (hU : QG.Canonical.DS.jointPowers (S.fock h) U.symm) (p : ℕ) :
    ∃ m : ℕ, ∃ C > (0 : ℝ), ∀ {v y : H.E},
      Graph ((S.fock h).energy.power m) (U v) y →
      ‖closingInverseNumber S h m (U v)‖^2 ≤ C*‖closingInverseNumber S h p v‖*‖y‖ := by
  obtain ⟨q, C, hq, hC, hTrans⟩ := rareReturn_outgoing_inverse_count_energy_transport S hh U hU p
  let E := (S.fock h).energy
  let N := (S.fock h).number
  let A := inversePower E q
  let B := inversePower N q
  let m := ⌈q⌉₊
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  have hN : N.nonnegative := number_nonnegative _
  refine ⟨m, C, hC, fun {v y} hy => ?_⟩
  obtain ⟨y₀, hy₀, hy₀N⟩ := powerMono hE hqm hy
  have hRead : A y₀ = U v := (inversePowerGraph hE hq _ _).mp hy₀
  have hPair : ⟪B (U v), B (U v)⟫_ℂ = ⟪A (B (U v)), B y₀⟫_ℂ := by
    calc
      _ = ⟪B (U v), A (B y₀)⟫_ℂ := by
        rw [← inverseCount_energy_commute S h hq y₀, hRead]
      _ = _ := ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (inversePowerSelfAdjoint hE hq)) _ _).symm
  have hSq : ‖B (U v)‖^2 ≤ C * ‖closingInverseNumber S h p v‖ * ‖y‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hPair]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hTrans v) ((inverseCount_norm_le N hN hq y₀).trans hy₀N)
        (norm_nonneg _) (by positivity)))
  rw [← inverseCount_closing S h m]
  exact (pow_le_pow_left₀ (norm_nonneg _) (inverseCount_norm_mono N hq hqm (U v)) 2).trans hSq

/-- Every measurable energy projection contracts the bounded inverse-count norm. -/
theorem rareReturn_outgoing_inverse_count_projection (S : Sectors H) (h : ℝ) (m : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (v : H.E) :
    ‖closingInverseNumber S h m ((S.fock h).energy.P I v)‖ ≤
      ‖closingInverseNumber S h m v‖ := by
  change ‖(ShellObservable.number.spectral S).bounded (closingInverseNumberSymbol m)
      ((S.fock h).energy.P I v)‖ ≤ _
  rw [← boundedInd _ hI,
    wickVertexDyadic_energyShell_commute S h ShellObservable.number
      (closingInverseNumberSymbol_borel m) (indBB hI), boundedInd _ hI]
  exact reached_projection_contract _ hI _

end QG.Scalar.Fields
