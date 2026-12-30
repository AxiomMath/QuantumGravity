import QG.Geometry.Hamiltonian.FlatBulk
import QG.Geometry.Hamiltonian.FlatKinetic
import QG.Geometry.Hamiltonian.BulkEnergy

/-! The integrated quadratic bulk and its error relative to the free energy. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

private theorem scalarSquare_integrable (f : Test) : Integrable (fun x => (f x)^2) := by
  simpa only [pow_two] using test_product (f.memLp 4) f

private theorem scalarGradient_integrable (f : Test) : Integrable (gradientSquare f) := by
  unfold gradientSquare
  apply integrable_finsetSum
  intro i _
  simpa only [testD_apply] using scalarSquare_integrable (testD i f)

private theorem freeEnergy_eq_sum (z : Label) : freeEnergy z =
    ((∫ x, tensorGradient z.1.1 x) + (∫ x, gradientSquare z.1.2 x) +
      (∫ x, tensorSquare z.2.1 x) + (∫ x, (z.2.2 x)^2)) / 2 := by
  have hq := tensorGradient_integrable z.1.1
  have hφ := scalarGradient_integrable z.1.2
  have hp := tensorSquare_integrable z.2.1
  have hπ := scalarSquare_integrable z.2.2
  unfold freeEnergy freeDensity
  rw [integral_div, integral_add ((hq.fun_add hφ).fun_add hp) hπ,
    integral_add (hq.fun_add hφ) hp, integral_add hq hφ]

theorem quadraticBulk_integral (c : Constants) (z : Label) (p : Potentials) (hp : PotentialEnd p) :
    Integrable (quadraticBulk c z p) ∧ (∫ x, quadraticBulk c z p x) =
      freeEnergy z + 2 * c.gamma * (∫ x, longitudinalSquare p.Y x) -
        (∫ x, gradientSquare p.u x) / (2 * c.gamma) := by
  obtain ⟨hP, hPi⟩ := flat_kinetic c z p hp
  obtain ⟨hF, hFi⟩ := flatBulk_integral c z p hp
  have hkin := hP.const_mul c.gamma
  have hscalar := (scalarSquare_integrable z.2.2).div_const 2
  have hgrad := (scalarGradient_integrable z.1.2).div_const 2
  have hflat := hF.div_const c.gamma
  have hmain := (hkin.fun_add hscalar).fun_add hgrad
  refine ⟨hmain.sub' hflat, ?_⟩
  simp only [quadraticBulk]
  rw [integral_sub hmain hflat, integral_add (hkin.fun_add hscalar) hgrad,
    integral_add hkin hscalar, integral_div, integral_div, integral_div, hPi, hFi,
    freeEnergy_eq_sum, kappa_sq]
  field_simp [(gamma_pos c).ne']
  ring

theorem quadraticBulk_bound (c : Constants) (z : Label) (p : Potentials) (hp : PotentialEnd p) :
    |(∫ x, quadraticBulk c z p x) - freeEnergy z| ≤
      (2 * c.gamma + 1 / (2 * c.gamma)) * ∫ x, potentialSquare p x := by
  let a : ℝ := ∫ x, longitudinalSquare p.Y x
  let b : ℝ := ∫ x, gradientSquare p.u x
  have hgrad (f : Function3) : 0 ≤ gradientSquare f :=
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg (hgrad p.u)
  have ha : 0 ≤ a := integral_nonneg fun x =>
    add_nonneg (Finset.sum_nonneg fun j _ => hgrad (p.Y j) x) (by positivity)
  have hγ : 0 < 2 * c.gamma := mul_pos (by norm_num) (gamma_pos c)
  have he : (∫ x, potentialSquare p x) = b + a :=
    integral_add (hp.scalar.gradient_decay.integrable (by decide)) (longitudinalSquare_integrable hp.vector)
  rw [(quadraticBulk_integral c z p hp).2, he]
  change |freeEnergy z + 2 * c.gamma * a - b / (2 * c.gamma) - freeEnergy z| ≤ _
  rw [show freeEnergy z + 2 * c.gamma * a - b / (2 * c.gamma) - freeEnergy z =
    2 * c.gamma * a - b / (2 * c.gamma) by ring]
  calc
    _ ≤ |2 * c.gamma * a| + |b / (2 * c.gamma)| := abs_sub _ _
    _ = 2 * c.gamma * a + b / (2 * c.gamma) := by
      rw [abs_of_nonneg (mul_nonneg hγ.le ha), abs_of_nonneg (div_nonneg hb hγ.le)]
    _ ≤ 2 * c.gamma * (b + a) + (b + a) / (2 * c.gamma) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hγ.le)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right ha) hγ.le)
    _ = _ := by ring

end QG.Geometry
