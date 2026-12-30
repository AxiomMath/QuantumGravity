import QG.Scalar.Scattering.Collision.Angular.AngularPowerJet
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of each finite angular power with local sup envelopes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private integrable_mulSum from QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionSeries
open private norm_angularMul_term_le from QG.Scalar.Scattering.Collision.Angular.Series

local instance angularPowerJetFinitePhaseTwo : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem norm_angularProductIntegrand_le {B D : AngularKernel} {R S : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ R) (hD : ∀ v u i j, ‖D v u i j‖ ≤ S)
    (v u w : Angle) (i j : Hel) : ‖∑ a, B v w i a * D w u a j‖ ≤ 9 * (R*S) := by
  calc
    _ ≤ ∑ a, ‖B v w i a * D w u a j‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Hel, R*S := Finset.sum_le_sum fun a _ => norm_angularMul_term_le hB hD v u w i j a
    _ = _ := by simp [Hel, Axis, Fintype.card_prod]

private theorem hasDerivAt_angularMul {s : Set ℝ} (hs : IsOpen s)
    (B B' D D' : ℝ → AngularKernel)
    (hB : ∀ y ∈ s, ∀ v u i j, HasDerivAt (fun t => B t v u i j) (B' y v u i j) y)
    (hD : ∀ y ∈ s, ∀ v u i j, HasDerivAt (fun t => D t v u i j) (D' y v u i j) y)
    (hmB : ∀ y ∈ s, ∀ i j, Measurable (fun z : Angle × Angle => B y z.1 z.2 i j))
    (hmB' : ∀ y ∈ s, ∀ i j, Measurable (fun z : Angle × Angle => B' y z.1 z.2 i j))
    (hmD : ∀ y ∈ s, ∀ i j, Measurable (fun z : Angle × Angle => D y z.1 z.2 i j))
    (hmD' : ∀ y ∈ s, ∀ i j, Measurable (fun z : Angle × Angle => D' y z.1 z.2 i j))
    {E E' F F' : ℝ → ℝ} (hEc : Continuous E) (hEc' : Continuous E')
    (hFc : Continuous F) (hFc' : Continuous F')
    (hE : ∀ y ∈ s, ∀ v u i j, ‖B y v u i j‖ ≤ E y)
    (hE' : ∀ y ∈ s, ∀ v u i j, ‖B' y v u i j‖ ≤ E' y)
    (hF : ∀ y ∈ s, ∀ v u i j, ‖D y v u i j‖ ≤ F y)
    (hF' : ∀ y ∈ s, ∀ v u i j, ‖D' y v u i j‖ ≤ F' y)
    (x : ℝ) (hx : x ∈ s) (v u : Angle) (i j : Hel) :
    HasDerivAt (fun y => angularMul (B y) (D y) v u i j)
      (angularMul (B' x) (D x) v u i j + angularMul (B x) (D' x) v u i j) x := by
  let a (y : ℝ) (w : Angle) := ∑ l, B y v w i l * D y w u l j
  let b (y : ℝ) (w : Angle) := ∑ l, B' y v w i l * D y w u l j
  let d (y : ℝ) (w : Angle) := ∑ l, B y v w i l * D' y w u l j
  let C (y : ℝ) := 9 * (E' y * F y) + 9 * (E y * F' y)
  have hC : Continuous C := (continuous_const.mul (hEc'.mul hFc)).add
    (continuous_const.mul (hEc.mul hFc'))
  let U := s ∩ {y | C y < C x + 1}
  have hU : U ∈ 𝓝 x := inter_mem (hs.mem_nhds hx)
    (hC.continuousAt.eventually_lt continuousAt_const (lt_add_one _))
  have ha (y : ℝ) (hy : y ∈ s) : Integrable (a y) phaseTwo :=
    integrable_mulSum (hmB y hy) (hmD y hy) (hE y hy) (hF y hy) v u i j
  have hb : Integrable (b x) phaseTwo :=
    integrable_mulSum (hmB' x hx) (hmD x hx) (hE' x hx) (hF x hx) v u i j
  have hd : Integrable (d x) phaseTwo :=
    integrable_mulSum (hmB x hx) (hmD' x hx) (hE x hx) (hF' x hx) v u i j
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (a y) phaseTwo :=
    (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy => (ha y hy).aestronglyMeasurable
  have hDeriv : ∀ᵐ w ∂phaseTwo, ∀ y ∈ U,
      HasDerivAt (fun t => a t w) (b y w + d y w) y := by
    apply Eventually.of_forall
    intro w y hy
    simp only [a, b, d, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun l _ => (hB y hy.1 v w i l).mul (hD y hy.1 w u l j)
  have hbound : ∀ᵐ w ∂phaseTwo, ∀ y ∈ U, ‖b y w + d y w‖ ≤ C x + 1 := by
    apply Eventually.of_forall
    intro w y hy
    calc
      _ ≤ ‖b y w‖ + ‖d y w‖ := norm_add_le _ _
      _ ≤ C y := add_le_add (norm_angularProductIntegrand_le (hE' y hy.1) (hF y hy.1) v u w i j)
        (norm_angularProductIntegrand_le (hE y hy.1) (hF' y hy.1) v u w i j)
      _ ≤ C x + 1 := hy.2.le
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hm (ha x hx)
    (hb.add hd).aestronglyMeasurable hbound (integrable_const (C x + 1)) hDeriv).2
  rw [integral_add hb hd] at H
  exact H

private theorem angularPowerJet_exists_continuous_entry_bound {s : Set ℝ}
    (J : ℕ → ℝ → AngularKernel)
    (hSup : ∀ k, ∃ E : ℝ → ℝ, Continuous E ∧ ∀ x ∈ s, ∀ v u i j, ‖J k x v u i j‖ ≤ E x)
    (n : ℕ) : ∀ k, ∃ E : ℝ → ℝ, Continuous E ∧
      ∀ x ∈ s, ∀ v u i j, ‖angularPowerJet (fun l => J l x) n k v u i j‖ ≤ E x := by
  induction n with
  | zero => exact hSup
  | succ n ih =>
    intro k
    choose E hEc hE using hSup
    choose F hFc hF using ih
    let G (x : ℝ) := ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) *
      ((9 * (E l x * F (k-l) x)) * phaseTwo.real univ)
    refine ⟨G, ?_, ?_⟩
    · apply continuous_finsetSum
      intro l _
      exact continuous_const.mul ((continuous_const.mul ((hEc l).mul (hFc (k-l)))).mul continuous_const)
    · intro x hx v u i j
      simp only [angularPowerJet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_angularMul_le (hE l x hx) (hF (k-l) x hx) v u i j)
        (Nat.cast_nonneg _)

/-- On an open parameter set, each finite angular power inherits the
entrywise derivative, angular measurability and continuous sup envelope. -/
theorem angularPowerJet_family {s : Set ℝ} (hs : IsOpen s) (J : ℕ → ℝ → AngularKernel)
    (hDeriv : ∀ k x, x ∈ s → ∀ v u i j, HasDerivAt (fun y => J k y v u i j) (J (k+1) x v u i j) x)
    (hMeas : ∀ k x, x ∈ s → ∀ i j, Measurable (fun z : Angle × Angle => J k x z.1 z.2 i j))
    (hSup : ∀ k, ∃ E : ℝ → ℝ, Continuous E ∧ ∀ x ∈ s, ∀ v u i j, ‖J k x v u i j‖ ≤ E x)
    (n : ℕ) :
    (∀ k x, x ∈ s → ∀ v u i j,
      HasDerivAt (fun y => angularPowerJet (fun l => J l y) n k v u i j)
        (angularPowerJet (fun l => J l x) n (k+1) v u i j) x) ∧
    (∀ k x, x ∈ s → ∀ i j, Measurable (fun z : Angle × Angle =>
      angularPowerJet (fun l => J l x) n k z.1 z.2 i j)) ∧
    (∀ k, ∃ E : ℝ → ℝ, Continuous E ∧
      ∀ x ∈ s, ∀ v u i j, ‖angularPowerJet (fun l => J l x) n k v u i j‖ ≤ E x) := by
  have hm (n k : ℕ) (x : ℝ) (hx : x ∈ s) (i j : Hel) :=
    measurable_angularPowerJet (fun l => J l x) n k (fun l _ => hMeas l x hx) i j
  have hE := angularPowerJet_exists_continuous_entry_bound J hSup
  refine ⟨?_, hm n, hE n⟩
  induction n with
  | zero => exact hDeriv
  | succ n ih =>
    intro k x hx v u i j
    let H (l m : ℕ) (y : ℝ) := angularMul (J l y) (angularPowerJet (fun d => J d y) n m) v u i j
    have hTerm (l m : ℕ) : HasDerivAt (H l m) (H (l+1) m x + H l (m+1) x) x := by
      obtain ⟨E, hEc, hEnt⟩ := hSup l
      obtain ⟨E', hEc', hEnt'⟩ := hSup (l+1)
      obtain ⟨F, hFc, hFent⟩ := hE n m
      obtain ⟨F', hFc', hFent'⟩ := hE n (m+1)
      exact hasDerivAt_angularMul hs (J l) (J (l+1))
        (fun y => angularPowerJet (fun d => J d y) n m)
        (fun y => angularPowerJet (fun d => J d y) n (m+1))
        (hDeriv l) (ih m) (hMeas l) (hMeas (l+1)) (hm n m) (hm n (m+1))
        hEc hEc' hFc hFc' hEnt hEnt' hFent hFent' x hx v u i j
    simp only [angularPowerJet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hd := HasDerivAt.fun_sum (u := Finset.range (k+1)) fun l _ =>
      (hTerm l (k-l)).const_mul (k.choose l : ℂ)
    refine hd.congr_deriv ?_
    change (∑ l ∈ Finset.range (k+1), (k.choose l : ℂ) *
      (H (l+1) (k-l) x + H l (k-l+1) x)) =
      ∑ l ∈ Finset.range (k+1+1), ((k+1).choose l : ℂ) * H l (k+1-l) x
    rw [Finset.sum_choose_succ_mul (fun l m => H l m x) k, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hlk := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [tsub_add_eq_add_tsub hlk, mul_add]
    exact add_comm _ _

end QG.Scalar.Scattering
