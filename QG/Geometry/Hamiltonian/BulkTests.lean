import QG.Geometry.Hamiltonian.BulkEnergy
import QG.Geometry.Hamiltonian.ConnectionEnd

/-! Vanishing fluxes for the bulk energy and the tested constraints. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry
open ScalarModel

private theorem admVector_current {h : Metric3} (hm : MatSmooth 2 h) : Current (admVector h) := by
  intro i
  exact (ContDiff.sum fun j _ => partialD_smooth (m := 1) (hm i j) j).sub
    (partialD_smooth (m := 1) (ContDiff.sum fun j _ => hm j j) i)

theorem excessFlux_current {h : Metric3} (hm : MatSmooth 2 h)
    (hpos : ∀ x, 0 < (h x).det) : Current (excessFlux h) := by
  have hD := densInv_smooth hm hpos
  have hΓ (a i j : Axis) : ContDiff ℝ 1 (fun y => gamma3 h y a i j) := christ_smooth hm hpos i a j
  intro k
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hD i j).mul (hΓ k i j)).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hD i k).mul (hΓ j i j))).sub
    (admVector_current hm k)

theorem flat_connFlux {h : Metric3} (hm : MatSmooth 1 h) (hs : ∀ x, (h x).IsSymm)
    (k : Axis) (x : Space3) : connFlux (fun i j => kr i j) (fun a i j => flatGamma h a i j x) k =
      admVector h k x := by
  have h₁ (i : Axis) : (∑ j, kr i j * flatGamma h k i j x) = flatGamma h k i i x := by
    simp [kr, ite_mul]
  have h₂ : (∑ i, ∑ j, kr i k * flatGamma h j i j x) = ∑ j, flatGamma h j k j x := by
    rw [Finset.sum_comm]
    simp only [sum_kr_mul]
  have he (i : Axis) : entryD h i i k x = entryD h i k i x := by
    unfold entryD
    rw [show (fun y => h y i k) = (fun y => h y k i) from funext fun y => (hs y).apply k i]
  change (∑ i, ∑ j, kr i j * flatGamma h k i j x) -
    (∑ i, ∑ j, kr i k * flatGamma h j i j x) = _
  rw [h₂, admVector, partialD_sum _ (f := fun j y => h y j j)
    (fun j _ => hm.differentiable le_rfl j j x)]
  simp only [h₁]
  simp only [flatGamma, he, add_sub_cancel_right]
  simp only [entryD, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The full Christoffel flux after subtraction of the ADM linear term. -/
theorem excessFlux_end {h : Metric3} (hm : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    (hpos : ∀ x, 0 < (h x).det) (hh : MetricEnd h) (hi : MetricEnd (fun x => (h x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (h x).det) (fun _ => 1)) :
    Current (excessFlux h) ∧ ∀ i, Falls 10 (excessFlux h i) := by
  refine ⟨excessFlux_current hm hpos, fun k => ?_⟩
  have hD (a b : Axis) : EndApprox 0 (fun x => densInv h x a b) (fun _ => kr a b) :=
    (hv.mul (hi.value a b)).congr (fun _ => rfl) (fun _ => one_mul _)
  have he : EndApprox 7 (fun x => connFlux (densInv h x) (gamma3 h x) k) (admVector h k) := by
    apply ((EndApprox.sum Finset.univ fun i _ => EndApprox.sum Finset.univ fun j _ =>
      (hD i j).mul (hh.connection hi k i j)).sub
      (EndApprox.sum Finset.univ fun i _ => EndApprox.sum Finset.univ fun j _ =>
        (hD i k).mul (hh.connection hi j i j))).congr
    · intro x
      rfl
    · exact flat_connFlux (hm.of_le (by decide)) hs k
  exact he.error

variable {c : Constants} {z : Label} {p : Potentials}

theorem bulk_constraint (hc : Constraints c z p) (hu : ContDiff ℝ 2 p.u) (x : Space3) :
    -2 * grad2 p.u x + divergence (excessFlux (metric c z p)) x = c.gamma * bulkEnergy c z p x := by
  let h := metric c z p
  have hm : MatSmooth 2 h := metric_smooth₂ c z hu
  have hs (y : Space3) : (h y).IsSymm := Matrix.IsSymm.ext fun i j => metric_symmetric c z p y j i
  have hpos (y : Space3) : 0 < (h y).det := metric_det_pos hc y
  have hsplit : (fun k y => connFlux (densInv h y) (gamma3 h y) k) =
      admVector h + excessFlux h := by
    funext k y
    simp only [Pi.add_apply, excessFlux]
    ring
  have he := curvatureVolume_eq_div_connFlux_add_connBulk hm hs hpos x
  rw [hsplit, Current.div_add (admVector_current hm) (excessFlux_current hm hpos),
    show divergence (admVector h) x = -2 * grad2 p.u x from
      admVector_div c z p x (hu.differentiable (by simp)),
    show curvatureVolume h x = c.gamma * kinetic c z p x from constrained_curvature hc x] at he
  unfold bulkEnergy
  rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ (gamma_pos c).ne']
  linear_combination -he

private theorem longitudinalFlux_end {Y : Vector3} (hY : ∀ i, EndField (Y i)) :
    Current (longitudinalFlux Y) ∧ ∀ i, Falls 10 (longitudinalFlux Y i) := by
  have hdiv := divergence_smooth fun i => (hY i).smooth
  have hd : Falls 7 (divergence Y) := Falls.sum _ fun i _ => (hY i).gradient i
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact (ContDiff.sum (fun j _ => (hY j).dirichlet_smooth i)).add
      (contDiff_const.mul (((hY i).smooth.of_le (by norm_num)).mul hdiv))
  · exact (Falls.sum _ (fun j _ => (hY j).field.mul ((hY j).gradient i))).add
      (((hY i).field.mul hd).scale _)

theorem metric_excessFlux_end (hc : Constraints c z p) (hp : PotentialEnd p)
    (hh : MetricEnd (metric c z p)) (hi : MetricEnd (fun x => (metric c z p x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (metric c z p x).det) (fun _ => 1)) :
    Current (excessFlux (metric c z p)) ∧ ∀ i, Falls 10 (excessFlux (metric c z p) i) :=
  excessFlux_end (metric_smooth₂ c z hp.scalar.smooth)
    (fun x => Matrix.IsSymm.ext fun i j => metric_symmetric c z p x j i)
    (metric_det_pos hc) hh hi hv

theorem integral_potentialSquare_eq_testedSource (hc : Constraints c z p) (hp : PotentialEnd p)
    (hh : MetricEnd (metric c z p)) (hi : MetricEnd (fun x => (metric c z p x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (metric c z p x).det) (fun _ => 1))
    (hS : Integrable (testedSource c z p)) (hP : Integrable (potentialSquare p)) :
    (∫ x, potentialSquare p x) = ∫ x, testedSource c z p x := by
  let J := excessFlux (metric c z p)
  let uJ : Vector3 := fun i x => p.u x * J i x
  let W := dirichletFlux p.u - (1/2 : ℝ) • uJ + longitudinalFlux p.Y
  have hJ := metric_excessFlux_end hc hp hh hi hv
  have hY := longitudinalFlux_end hp.vector
  have huJ : Current uJ := fun i => (hp.scalar.smooth.of_le (by norm_num)).mul (hJ.1 i)
  have hs : Current W := (Current.sub hp.scalar.dirichlet_smooth (huJ.scale _)).add hY.1
  have hd (i : Axis) : Falls 10 (W i) :=
    (((hp.scalar.field.mul (hp.scalar.gradient i)).sub
      (((hp.scalar.field.mul (hJ.2 i)).weaken (by decide : 10 ≤ 3+10)).scale (1/2))).add (hY.2 i))
  have hprod (x : Space3) : divergence uJ x =
      (∑ i, partialD p.u i x * J i x) + p.u x * divergence J x := by
    have he (i : Axis) : partialD (uJ i) i x =
        p.u x * partialD (J i) i x + partialD p.u i x * J i x := by
      change partialD (fun y => p.u y * J i y) i x = _
      rw [partialD_mul (hp.scalar.smooth.differentiable (by simp) x)
        ((hJ.1 i).differentiable one_ne_zero x), mul_comm (J i x)]
    simp only [divergence, he, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  have hW : divergence W = fun x => potentialSquare p x - testedSource c z p x := by
    funext x
    change divergence (dirichletFlux p.u - (1/2 : ℝ) • uJ + longitudinalFlux p.Y) x = _
    rw [Current.div_add (Current.sub hp.scalar.dirichlet_smooth (huJ.scale _)) hY.1,
      Current.div_sub hp.scalar.dirichlet_smooth (huJ.scale _), div_scale, hprod,
      hp.scalar.dirichlet, longitudinal_energy hp.vector]
    simp only [constrained_vector hc (fun i => (hp.vector i).smooth), potentialSquare, testedSource, J]
    linear_combination (-p.u x / 2) * bulk_constraint hc hp.scalar.smooth x
  have hz := divergence_zero hs hd (by rw [hW]; exact hP.sub hS)
  rw [hW, integral_sub hP hS] at hz
  exact sub_eq_zero.mp hz

theorem adm_eq_integral_bulkEnergy (hc : Constraints c z p) (hp : PotentialEnd p)
    (hh : MetricEnd (metric c z p)) (hi : MetricEnd (fun x => (metric c z p x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (metric c z p x).det) (fun _ => 1))
    (hL : Integrable (grad2 p.u)) (hB : Integrable (bulkEnergy c z p)) :
    adm c p = ∫ x, bulkEnergy c z p x := by
  have hJ := metric_excessFlux_end hc hp hh hi hv
  have he : divergence (excessFlux (metric c z p)) =
      fun x => c.gamma * bulkEnergy c z p x + 2 * grad2 p.u x := by
    funext x
    linear_combination bulk_constraint hc hp.scalar.smooth x
  have ha := hB.const_mul c.gamma
  have hb := hL.const_mul 2
  have hz := divergence_zero hJ.1 hJ.2 (by rw [he]; exact ha.add hb)
  rw [he, integral_add ha hb, integral_const_mul, integral_const_mul] at hz
  unfold adm
  field_simp [(gamma_pos c).ne']
  linear_combination -hz

end QG.Geometry
