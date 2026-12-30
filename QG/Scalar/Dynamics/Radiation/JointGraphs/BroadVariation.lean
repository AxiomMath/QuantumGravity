import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadDates
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadTailExpand
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion
import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice

/-! Signed Duhamel iteration in the joint fluctuation graphs, `sp:II:dy:moving`. Transport
the actual residual from each intermediate date to the final date. Testing against a
spectral projection avoids differentiating the correction. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open Einstein (JointColumn ForwardExpansion)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {t : ℝ}
    {U V : ℕ → ℝ → ℝ → Unitary H H}

/-- The normalized derivative in the moving frame admits joint approximations
to every order. The approximating column can depend on the date sequence. -/
structure BroadVariation (E : Spectrum H) (L : ℕ → ℝ) (t : ℝ)
    (U V : ℕ → ℝ → ℝ → Unitary H H) : Prop where
  identity : ∀ᶠ n in atTop, ∀ r x, U n r r x = x ∧ V n r r x = x
  columns : ∀ r s : ℕ → ℝ, (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
    ∀ v, JointColumn E L v → JointColumn E L (fun n => V n (r n) (s n) (v n))
  derivative : ∀ r s : ℕ → ℝ, (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
    ∀ v : ℕ → movingEnergyCore E, JointColumn E L (fun n => (v n).1) →
    ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
    ∀ p > (0 : ℝ), ∃ u, JointColumn E L u ∧ ∀ᶠ n in atTop, ∃ d : H.E,
      HasDerivAt (fun a => U n a (s n) (V n (r n) a (v n).1)) (U n (q n) (s n) d) (q n) ∧
      ‖(L n : ℂ) • d - u n‖ ≤ (L n)^(-p)

/-- A projected bound for all joint inputs and both time orientations. -/
def BroadProjected (E : Spectrum H) (L : ℕ → ℝ) (t : ℝ)
    (U : ℕ → ℝ → ℝ → Unitary H H) (P : ℕ → Op H) (γ : ℝ) : Prop :=
  ∀ r s : ℕ → ℝ, (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
    ∀ v, JointColumn E L v →
      ∀ᶠ n in atTop, ‖P n (U n (r n) (s n) (v n))‖ ≤ L n^γ

variable {P : ℕ → Op H} {γ : ℝ} {r s : ℕ → ℝ}

theorem broad_projected_start (hL : Tendsto L atTop atTop)
    (hP : ∀ n v, ‖P n v‖ ≤ ‖v‖) (hγ : 0 < γ) : BroadProjected E L t U P γ := by
  intro r s _ _ v hv
  obtain ⟨A,hA,hB⟩ := hv.price hL 0
  filter_upwards [hB,hA γ hγ] with n hB hRate
  obtain ⟨z,hz,hn⟩ := hB.2
  rw [Nat.cast_zero,powerZero] at hz
  rw [abs_of_nonneg hB.1, zero_add] at hRate
  exact (hP n _).trans ((U n (r n) (s n)).norm_map _ |>.le.trans
    ((congrArg norm hz).le.trans (hn.trans hRate)))

private theorem BroadVariation.core (h : BroadVariation E L t U V)
    (hL : Tendsto L atTop atTop) (hP : ∀ n v, ‖P n v‖ ≤ ‖v‖)
    (hγ : BroadProjected E L t U P γ)
    (hr : ∀ n, r n ∈ uIcc 0 t) (hs : ∀ n, s n ∈ uIcc 0 t)
    {v : ℕ → movingEnergyCore E} (hv : JointColumn E L (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ‖P n ((L n : ℂ) • (V n (r n) (s n) (v n).1 -
      U n (r n) (s n) (v n).1))‖ ≤ |t| * (2 * L n^γ) := by
  let f (n : ℕ) (a : ℝ) := (L n : ℂ) • U n a (s n) (V n (r n) a (v n).1)
  have step (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc 0 t) :
      ∀ᶠ n in atTop, HasDerivAt (f n) (deriv (f n) (q n)) (q n) ∧
        ‖P n (deriv (f n) (q n))‖ ≤ 2 * L n^γ := by
    obtain ⟨u,hu,hd⟩ := h.derivative r s hr hs v hv q hq (|γ|+1) (by positivity)
    filter_upwards [hd,hγ q s hq hs u hu,hL.eventually_ge_atTop 1] with n hD hU hl
    obtain ⟨d,hd,he⟩ := hD
    have hF : HasDerivAt (f n) (U n (q n) (s n) ((L n : ℂ) • d)) (q n) := by
      rw [map_smul]
      exact hd.const_smul _
    rw [hF.deriv]
    refine ⟨hF,?_⟩
    let T := U n (q n) (s n)
    have hNear : ‖P n (T ((L n : ℂ) • d)) - P n (T (u n))‖ ≤ L n^γ := by
      rw [← map_sub,← map_sub]
      apply (hP n _).trans
      rw [T.norm_map]
      exact he.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith [neg_le_abs γ]))
    exact (norm_le_norm_sub_add _ (P n (T (u n)))).trans
      ((add_le_add hNear hU).trans_eq (two_mul _).symm)
  have hd := broad_dates_all (t := t)
    (p := fun n a => HasDerivAt (f n) (deriv (f n) a) a) (fun q hq => (step q hq).mono fun _ z => z.1)
  have hBound := broad_dates_bound hr hs hd P (M := fun n => 2 * L n^γ)
    (fun q hq => (step q hq).mono fun _ z => z.2)
  filter_upwards [hBound,h.identity] with n hb h₀
  dsimp only [f] at hb
  rw [(h₀ (s n) _).1,(h₀ (r n) _).2,← map_sub,← smul_sub] at hb
  exact hb

/-- Projecting after the evolution gives the same power for the scaled
difference of the two evolutions. Approximate general inputs on the core
before differentiating. -/
theorem BroadVariation.projected (h : BroadVariation E L t U V)
    (hE : E.nonnegative) (hL : Tendsto L atTop atTop) (hP : ∀ n v, ‖P n v‖ ≤ ‖v‖)
    (hγ : BroadProjected E L t U P γ)
    (hr : ∀ n, r n ∈ uIcc 0 t) (hs : ∀ n, s n ∈ uIcc 0 t)
    {v : ℕ → H.E} (hv : JointColumn E L v) :
    ∀ᶠ n in atTop, ‖P n ((L n : ℂ) • (V n (r n) (s n) (v n) -
      U n (r n) (s n) (v n)))‖ ≤ (2*|t|+2) * L n^γ := by
  obtain ⟨w,hw,he⟩ := broad_column_core hE hL hv
  filter_upwards [h.core hL hP hγ hr hs hw,he (|γ|+1) (by positivity),hL.eventually_ge_atTop 1]
    with n hCore hNear hl
  let X := V n (r n) (s n)
  let Y := U n (r n) (s n)
  let D (z : H.E) := P n ((L n : ℂ) • (X z - Y z))
  have hErr (Z : Unitary H H) :
      ‖P n ((L n : ℂ) • Z (v n - (w n).1))‖ ≤ L n^γ := by
    refine (hP n _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hl),Z.norm_map]
    refine (mul_le_mul_of_nonneg_left hNear (zero_le_one.trans hl)).trans ?_
    nth_rw 1 [← Real.rpow_one (L n)]
    rw [← Real.rpow_add (zero_lt_one.trans_le hl)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith [neg_le_abs γ])
  have hDiff : D (v n) - D (w n).1 =
      P n ((L n : ℂ) • X (v n - (w n).1)) - P n ((L n : ℂ) • Y (v n - (w n).1)) := by
    simp only [D,map_sub,smul_sub]
    abel
  refine (norm_le_norm_sub_add (D (v n)) (D (w n).1)).trans ?_
  rw [hDiff]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add (hErr X) (hErr Y))) hCore).trans_eq
    (by ring)

end QG.Scalar.Dynamics.Radiation
