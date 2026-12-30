import QG.Scalar.Scattering.PairComparison.EvenBound
import QG.Scalar.Scattering.Trees.Vertices.Homogeneous
import QG.Scalar.Scattering.Trees.Vertices.TreeScale
import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth

/-! Uniform quadratic cancellation in a four-leg action coefficient. Independent
transfer momenta let us rescale only the slowly varying quadratic waves. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff
namespace QG.Scalar.Scattering
open ScalarModel

local notation "I₄" => PairIndex 2 2

/-- External momenta and modes, regular quadratic modes, rescaled transfer
momenta and rescaled quadratic modes. -/
abbrev PairParameters := (I₄ → Four) × (I₄ → Mode) × (Finset I₄ → Mode) ×
  (Finset I₄ → Four) × (Finset I₄ → Mode)

def pairPlane (P : PairParameters) (x z : ℝ) (t : I₄ → ℝ) (X : Four) : Mode :=
  x • (∑ i, insertWave P.1 {i} (P.2.1 i) t X) +
    ∑ A ∈ Finset.univ.powersetCard 2,
      ((x^2 : ℝ) • insertWave P.1 A (P.2.2.1 A) t X +
      (∏ i ∈ A, t i) • cis (minkowski (P.2.2.2.1 A) (z • X)) • P.2.2.2.2 A)

def pairProfile (c : Constants) (P : PairParameters) (x z : ℝ) : ℂ :=
  coefficient Finset.univ (lagrangian c ∘ pairPlane P x z)

private theorem pairPlane_zero (P : PairParameters) (x z : ℝ) (X : Four) :
    pairPlane P x z 0 X = 0 := by
  simp only [pairPlane, insertWave, Finset.prod_singleton,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro A hA
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by
    rw [(Finset.mem_powersetCard.mp hA).2]
    decide)
  have hz : (∏ _i ∈ A, (0 : ℝ)) = 0 := Finset.prod_eq_zero hi rfl
  simp only [hz, zero_smul, smul_zero, zero_add]

private theorem smooth_pairPlane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → PairParameters} {x z : E → ℝ} {t : E → I₄ → ℝ} {X : E → Four} {b : E}
    (hp : ContDiffAt ℝ ∞ P b) (hx : ContDiffAt ℝ ∞ x b) (hz : ContDiffAt ℝ ∞ z b)
    (ht : ContDiffAt ℝ ∞ t b) (hX : ContDiffAt ℝ ∞ X b) :
    ContDiffAt ℝ ∞ (fun y => pairPlane (P y) (x y) (z y) (t y) (X y)) b := by
  simp only [pairPlane]
  refine (hx.smul (ContDiffAt.sum fun i _ =>
    smooth_insertWave {i} hp.fst (contDiffAt_pi.mp hp.snd.fst i) ht hX)).add ?_
  refine ContDiffAt.sum fun A _ => ((hx.pow 2).smul
    (smooth_insertWave A hp.fst (contDiffAt_pi.mp hp.snd.snd.fst A) ht hX)).add ?_
  have hpA := contDiffAt_pi.mp hp.snd.snd.snd.fst A
  have hZ := hz.smul hX
  have hphase : ContDiffAt ℝ ∞
      (fun y => minkowski ((P y).2.2.2.1 A) (z y • X y)) b :=
    (hpA.fst.neg.mul hZ.fst).add (hpA.snd.inner ℝ hZ.snd)
  have hc := (contDiffAt_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp b hphase)
  exact (contDiffAt_prod fun i _ => contDiffAt_pi.mp ht i).smul
    (hc.cexp.smul (contDiffAt_pi.mp hp.snd.snd.snd.snd A))

theorem smooth_pairProfile (c : Constants) :
    ContDiff ℝ ∞ (fun y : PairParameters × ℝ × ℝ => pairProfile c y.1 y.2.1 y.2.2) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let V (w : (PairParameters × ℝ × ℝ) × (I₄ → ℝ)) := pairPlane w.1.1 w.1.2.1 w.1.2.2 w.2
  have hV : ContDiffAt ℝ ∞ (Function.uncurry V) ((y, 0), 0) :=
    smooth_pairPlane contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd.fst
      contDiffAt_fst.fst.snd.snd contDiffAt_fst.snd contDiffAt_snd
  exact smooth_coefficient Finset.univ
    (fun w : PairParameters × ℝ × ℝ => lagrangian c ∘ pairPlane w.1 w.2.1 w.2.2) y
    (smooth_lagrangian c V (y, 0) hV (pairPlane_zero _ _ _ _))

private theorem pairPlane_neg (P : PairParameters) (x z : ℝ) (t : I₄ → ℝ) :
    pairPlane P (-x) z t = pairPlane P x z (fun i => -1 * t i) := by
  funext X
  simp only [pairPlane, insertWave, Finset.prod_singleton,
    neg_one_mul, neg_smul, Finset.sum_neg_distrib, smul_neg, neg_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  have hprod : (∏ i ∈ A, -t i) = ∏ i ∈ A, t i := by
    simp only [← neg_one_mul (t _), Finset.prod_mul_distrib, Finset.prod_const,
      (Finset.mem_powersetCard.mp hA).2]
    norm_num
  rw [hprod]

theorem pairProfile_even (c : Constants) (P : PairParameters) (x z : ℝ) :
    pairProfile c P (-x) z = pairProfile c P x z := by
  have he := coefficient_diagonal Finset.univ (lagrangian c ∘ pairPlane P x z)
    (fun _ => -1) (fun _ => by norm_num)
  have hsign : (∏ _i : I₄, (-1 : ℝ)) = 1 := by norm_num [PairIndex]
  rw [hsign, one_smul] at he
  simpa only [pairProfile, Function.comp_def, pairPlane_neg] using he

theorem pairProfile_zero (c : Constants) (P : PairParameters) (z : ℝ) :
    pairProfile c P 0 z = (z^2 : ℝ) • pairProfile c P 0 1 := by
  have he : lagrangian c ∘ pairPlane P 0 z =
      (z^2 : ℝ) • (lagrangian c ∘ pairPlane P 0 1) := by
    funext t
    change lagrangian c (pairPlane P 0 z t) = (z^2 : ℝ) • lagrangian c (pairPlane P 0 1 t)
    rw [← lagrangian_dilate]
    congr 1
    funext X
    simp [pairPlane]
  rw [pairProfile, he, coefficient_real_smul, pairProfile]

theorem pairProfile_bound (c : Constants) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : PairParameters, ‖P‖ ≤ B →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖pairProfile c P x x‖ ≤ C * x ^ 2 := by
  let : ProperSpace CTensor := FiniteDimensional.proper ℂ CTensor
  obtain ⟨C, hC, h⟩ := even_quadratic_bound (isCompact_closedBall (0 : PairParameters) B)
    (pairProfile c) (smooth_pairProfile c) (pairProfile_even c) (pairProfile_zero c)
  exact ⟨C, hC, fun P hp => h P (by simpa [Metric.mem_closedBall] using hp)⟩

end QG.Scalar.Scattering
