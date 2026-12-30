import QG.Geometry.Constraints.WeightedCharges

/-! Positivity and rigidity of the free energy on the completed data space. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

private theorem weightedEnd {s : ℕ} (u : Sob (s+3) 0) : EndField (sobValue (s+2) 0 u) := by
  refine ⟨(sobValue_smooth _ _ u).of_le (by simp), sobValue_falls _ _ u, fun i => ?_⟩
  rw [sobValue_deriv]
  exact sobValue_falls _ _ _

private theorem weighted_square_integrable {s : ℕ} (u : Sob (s+2) 1) :
    Integrable (fun x => (sobValue (s+1) 1 u x)^2) := by
  have h : Falls 7 (sobValue (s+1) 1 u) := sobValue_falls _ _ u
  simpa only [pow_two] using (h.mul h).integrable (by decide)

theorem weighted_free_integrable {s : ℕ} (Z : FreeData s) : Integrable (readData Z).freeDensity := by
  have hq : Integrable (fun x => ∑ i, ∑ j, gradientSquare ((readData Z).q i j) x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (weightedEnd (Z.1.1 i j)).gradient_decay.integrable (by decide)
  have hφ : Integrable (gradientSquare (readData Z).phi) :=
    (weightedEnd Z.1.2).gradient_decay.integrable (by decide)
  have hp : Integrable (fun x => ∑ i, ∑ j, ((readData Z).p i j x)^2) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      weighted_square_integrable (Z.2.1 i j)
  have hπ : Integrable (fun x => ((readData Z).pi x)^2) := weighted_square_integrable Z.2.2
  exact (((hq.fun_add hφ).fun_add hp).fun_add hπ).div_const 2

private theorem gradSquare_nonneg (f : Function3) (x : Space3) : 0 ≤ gradientSquare f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem weighted_freeDensity_nonneg {s : ℕ} (Z : FreeData s) : 0 ≤ (readData Z).freeDensity :=
  fun x => div_nonneg
    (add_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gradSquare_nonneg ((readData Z).q i j) x)
      (gradSquare_nonneg (readData Z).phi x))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    (by norm_num)

theorem weighted_free_nonneg {s : ℕ} (Z : FreeData s) : 0 ≤ (readData Z).freeEnergy :=
  integral_nonneg (weighted_freeDensity_nonneg Z)

private theorem weighted_freeDensity_continuous {s : ℕ} (Z : FreeData s) :
    Continuous (readData Z).freeDensity := by
  have hg {f : Function3} (hf : EndField f) : Continuous (gradientSquare f) :=
    continuous_finsetSum _ fun i _ => ((hf.deriv i).continuous).pow 2
  have hq : Continuous (fun x => ∑ i, ∑ j, gradientSquare ((readData Z).q i j) x) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hg (weightedEnd (Z.1.1 i j))
  have hp : Continuous (fun x => ∑ i, ∑ j, ((readData Z).p i j x)^2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((sobValue (s+1) 1 (Z.2.1 i j)).continuous).pow 2
  have hπ : Continuous (fun x => ((readData Z).pi x)^2) :=
    ((sobValue (s+1) 1 Z.2.2).continuous).pow 2
  exact (((hq.add (hg (weightedEnd Z.1.2))).add hp).add hπ).div_const 2

private theorem sob_zero_of_field {s d : ℕ} {u : Sob (s+1) d}
    (h : (sobValue s d u : Function3) = 0) : u = 0 := by
  refine sobValue_ext u 0 fun x => ?_
  rw [map_zero]
  exact congrFun h x

private theorem sob_zero_of_gradient {s : ℕ} {u : Sob (s+3) 0}
    (h : ∀ x, gradientSquare (sobValue (s+2) 0 u) x = 0) : u = 0 :=
  sob_zero_of_field ((weightedEnd u).zero_of_gradient h)

theorem weighted_free_rigid {s : ℕ} (Z : FreeData s) : (readData Z).freeEnergy = 0 → Z = 0 := by
  intro h
  let z := readData Z
  have hd : z.freeDensity = 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (weighted_freeDensity_nonneg Z) (weighted_free_integrable Z)).mp h)
    (weighted_freeDensity_continuous Z) continuous_zero
  have hzero (x : Space3) : (∑ i, ∑ j, gradientSquare (z.q i j) x) = 0 ∧
      gradientSquare z.phi x = 0 ∧ (∑ i, ∑ j, (z.p i j x)^2) = 0 ∧ (z.pi x)^2 = 0 := by
    have he := congrFun hd x
    change ((∑ i, ∑ j, gradientSquare (z.q i j) x) + gradientSquare z.phi x +
      (∑ i, ∑ j, (z.p i j x)^2) + (z.pi x)^2) / 2 = 0 at he
    have hq : 0 ≤ ∑ i, ∑ j, gradientSquare (z.q i j) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gradSquare_nonneg _ _
    have hp : 0 ≤ ∑ i, ∑ j, (z.p i j x)^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hφ := gradSquare_nonneg z.phi x
    have hπ := sq_nonneg (z.pi x)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq (i j : Axis) : Z.1.1 i j = 0 := by
    apply sob_zero_of_gradient
    intro x
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => gradSquare_nonneg (z.q a b) x)).mp (hzero x).1 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => gradSquare_nonneg (z.q i b) x)).mp
      hi j (Finset.mem_univ j)
  have hp (i j : Axis) : Z.2.1 i j = 0 := by
    apply sob_zero_of_field
    funext x
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg (z.p a b x))).mp (hzero x).2.2.1 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (z.p i b x))).mp
      hi j (Finset.mem_univ j))
  have hφ : Z.1.2 = 0 := sob_zero_of_gradient fun x => (hzero x).2.1
  have hπ : Z.2.2 = 0 := sob_zero_of_field (funext fun x => sq_eq_zero_iff.mp (hzero x).2.2.2)
  exact Prod.ext (Prod.ext (funext fun i => funext (hq i)) hφ)
    (Prod.ext (funext fun i => funext (hp i)) hπ)

end QG.Geometry
