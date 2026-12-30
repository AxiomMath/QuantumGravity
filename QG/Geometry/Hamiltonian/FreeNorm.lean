import QG.Geometry.Hamiltonian.FreeEnergy

/-! The free energy is a positive definite quadratic form on the TT and scalar test data. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

theorem test_falls (d : ℕ) (f : Test) : Falls (3 + 4 * d) f := by
  have h := sobValue_falls 0 d (includeTest 1 d f)
  rwa [sobValue_test] at h

private theorem test_endField (f : Test) : EndField f := by
  refine ⟨f.smooth _, test_falls 0 f, fun i => ?_⟩
  exact test_falls 1 (testD i f)

private theorem test_square_integrable (f : Test) : Integrable (fun x => (f x)^2) := by
  simpa only [pow_two] using ((test_falls 1 f).mul (test_falls 1 f)).integrable (by decide)

theorem tensorSquare_integrable (q : TT) : Integrable (tensorSquare q) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => test_square_integrable (q.val i j)

theorem tensorGradient_integrable (q : TT) : Integrable (tensorGradient q) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (test_endField (q.val i j)).gradient_decay.integrable (by decide)

theorem freeDensity_integrable (z : Label) : Integrable (freeDensity z) := by
  unfold freeDensity
  apply Integrable.div_const
  exact (((tensorGradient_integrable z.1.1).fun_add
    ((test_endField z.1.2).gradient_decay.integrable (by decide))).fun_add
      (tensorSquare_integrable z.2.1)).fun_add (test_square_integrable z.2.2)

private theorem gradientSquare_nonneg (f : Function3) (x : Space3) : 0 ≤ gradientSquare f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem tensorGradient_nonneg (q : TT) (x : Space3) : 0 ≤ tensorGradient q x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gradientSquare_nonneg _ _

private theorem tensorSquare_nonneg (q : TT) (x : Space3) : 0 ≤ tensorSquare q x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem freeDensity_nonneg (z : Label) : 0 ≤ freeDensity z := fun x =>
  div_nonneg (add_nonneg (add_nonneg (add_nonneg (tensorGradient_nonneg _ _) (gradientSquare_nonneg _ _))
    (tensorSquare_nonneg _ _)) (sq_nonneg _)) (by norm_num)

theorem freeEnergy_nonneg (z : Label) : 0 ≤ freeEnergy z :=
  integral_nonneg (freeDensity_nonneg z)

private theorem freeDensity_continuous (z : Label) : Continuous (freeDensity z) := by
  have hg (f : Test) : Continuous (gradientSquare f) :=
    continuous_finsetSum _ fun i _ => (partialD_continuous (f.smooth 1) i).pow 2
  have ht : Continuous (tensorGradient z.1.1) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hg (z.1.1.val i j)
  have hp : Continuous (tensorSquare z.2.1) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((z.2.1.val i j).continuous).pow 2
  exact (((ht.add (hg z.1.2)).add hp).add (z.2.2.continuous.pow 2)).div_const 2

private theorem tt_zero_of_gradient (q : TT) (h : ∀ x, tensorGradient q x = 0) : q = 0 := by
  apply Subtype.ext
  funext i j
  apply SchwartzMap.ext
  have hentry (x : Space3) : gradientSquare (q.val i j) x = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun _ _ => gradientSquare_nonneg (q.val a _) x)).mp (h x) i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => gradientSquare_nonneg (q.val i b) x)).mp hi j (Finset.mem_univ j)
  exact congrFun ((test_endField (q.val i j)).zero_of_gradient hentry)

private theorem tt_zero_of_square (q : TT) (h : ∀ x, tensorSquare q x = 0) : q = 0 := by
  apply Subtype.ext
  funext i j
  apply SchwartzMap.ext
  intro x
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (q.val a b x))).mp (h x) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => sq_nonneg (q.val i b x))).mp hi j (Finset.mem_univ j))

theorem freeEnergy_eq_zero_iff (z : Label) : freeEnergy z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hd : freeDensity z = 0 := Measure.eq_of_ae_eq
      ((integral_eq_zero_iff_of_nonneg (freeDensity_nonneg z) (freeDensity_integrable z)).mp h)
      (freeDensity_continuous z) continuous_zero
    have hz (x : Space3) : tensorGradient z.1.1 x = 0 ∧ gradientSquare z.1.2 x = 0 ∧
        tensorSquare z.2.1 x = 0 ∧ (z.2.2 x)^2 = 0 := by
      have he := congrFun hd x
      change (tensorGradient z.1.1 x + gradientSquare z.1.2 x + tensorSquare z.2.1 x + (z.2.2 x)^2) / 2 = 0 at he
      have hq := tensorGradient_nonneg z.1.1 x
      have hf := gradientSquare_nonneg z.1.2 x
      have hp := tensorSquare_nonneg z.2.1 x
      have hg := sq_nonneg (z.2.2 x)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine Prod.ext (Prod.ext (tt_zero_of_gradient _ fun x => (hz x).1) ?_)
      (Prod.ext (tt_zero_of_square _ fun x => (hz x).2.2.1) ?_)
    · apply SchwartzMap.ext
      exact congrFun ((test_endField z.1.2).zero_of_gradient fun x => (hz x).2.1)
    · apply SchwartzMap.ext
      exact fun x => sq_eq_zero_iff.mp (hz x).2.2.2
  · rintro rfl
    simp [freeEnergy, freeDensity, tensorGradient, tensorSquare, gradientSquare, partialD]

end QG.Geometry
