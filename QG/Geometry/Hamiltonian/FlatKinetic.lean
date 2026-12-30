import QG.Geometry.Hamiltonian.FreeNorm
import QG.Geometry.Constraints.OneForm
import QG.Geometry.Constraints.Sources

/-! Flat kinetic energy and orthogonality of the TT and longitudinal terms. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

private def ttFlux (q : TT) (Y : Vector3) (i : Axis) (x : Space3) : ℝ :=
  ∑ j, Y j x * q.val i j x

private theorem divergence_ttFlux (q : TT) {Y : Vector3} (h : ∀ i, EndField (Y i)) (x : Space3) :
    divergence (ttFlux q Y) x = gradientPair Y q x := by
  have hm (i j : Axis) : DifferentiableAt ℝ (fun x => Y j x * q.val i j x) x :=
    (((h j).smooth.differentiable (by simp)) x).fun_mul (SchwartzMap.differentiableAt _)
  have hp (i : Axis) : partialD (ttFlux q Y i) i x =
      ∑ j, (partialD (Y j) i x * q.val i j x + Y j x * partialD (q.val i j) i x) := by
    unfold ttFlux
    rw [partialD_sum _ (fun j _ => hm i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialD_mul ((h j).smooth.differentiable (by simp) x) (SchwartzMap.differentiableAt _)]
    ring
  unfold divergence gradientPair
  simp only [hp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => partialD (Y j) i x * q.val i j x),
    Finset.sum_comm (f := fun i j => Y j x * partialD (q.val i j) i x)]
  simp only [← Finset.mul_sum, (tt_spec q).2.2, mul_zero, Finset.sum_const_zero, add_zero]

set_option maxHeartbeats 600000 in
private theorem gradientPair_end_zero (q : TT) {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (gradientPair Y q) ∧ (∫ x, gradientPair Y q x) = 0 := by
  have hq (i j : Axis) : Falls 7 (q.val i j) := test_falls 1 (q.val i j)
  have hrow (j : Axis) : Falls 14 (fun x => ∑ i, partialD (Y j) i x * q.val i j x) :=
    Falls.sum Finset.univ fun i _ => Falls.mul (d := 7) (e := 7)
      (f := partialD (Y j) i) (g := q.val i j) ((h j).gradient i) (hq i j)
  have hfalls : Falls 14 (gradientPair Y q) := Falls.sum Finset.univ fun j _ => hrow j
  have hi : Integrable (gradientPair Y q) := hfalls.integrable (by decide)
  refine ⟨hi, ?_⟩
  have hs (i : Axis) : ContDiff ℝ 1 (ttFlux q Y i) :=
    ContDiff.sum fun j _ => ((h j).smooth.of_le (by norm_num)).mul ((q.val i j).smooth 1)
  have hf (i : Axis) : Falls 10 (ttFlux q Y i) :=
    Falls.sum Finset.univ fun j _ => Falls.mul (d := 3) (e := 7)
      (f := Y j) (g := q.val i j) (h j).field (hq i j)
  have he : divergence (ttFlux q Y) = gradientPair Y q := funext (divergence_ttFlux q h)
  have hv : Integrable (divergence (ttFlux q Y)) := by rw [he]; exact hi
  have hz := divergence_zero (v := ttFlux q Y) hs hf hv
  rwa [he] at hz

private theorem tt_pair_pointwise (q : TT) (Y : Vector3) (x : Space3) :
    (∑ i, ∑ j, q.val i j x * longitudinal Y i j x) = 2 * gradientPair Y q x := by
  have hdr (i j : Axis) : q.val i j x * longitudinal Y i j x =
      (partialD (Y j) i x * q.val i j x + partialD (Y i) j x * q.val i j x) -
        (2 / 3 * divergence Y x) * (kr i j * q.val i j x) := by
    unfold longitudinal
    ring
  have ht (i : Axis) : (∑ j, kr i j * q.val i j x) = q.val i i x := by
    simp [kr]
  have hswap : (∑ i, ∑ j, partialD (Y j) i x * q.val i j x) = gradientPair Y q x :=
    Finset.sum_comm
  have hsym : (∑ i, ∑ j, partialD (Y i) j x * q.val i j x) = gradientPair Y q x := by
    unfold gradientPair
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [(tt_spec q).1 i j]
  simp only [hdr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ht,
    (tt_spec q).2.1, mul_zero, sub_zero, hswap, hsym]
  ring

/-- TT data are orthogonal to the flat longitudinal tensor on the entire Euclidean end. -/
theorem tt_longitudinal_pair (q : TT) {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (fun x => ∑ i, ∑ j, q.val i j x * longitudinal Y i j x) ∧
      (∫ x, ∑ i, ∑ j, q.val i j x * longitudinal Y i j x) = 0 := by
  obtain ⟨hi, hz⟩ := gradientPair_end_zero q h
  rw [funext (tt_pair_pointwise q Y)]
  exact ⟨hi.const_mul 2, by rw [integral_const_mul, hz, mul_zero]⟩

private def mixedGradient (Y : Vector3) (x : Space3) : ℝ :=
  ∑ i, ∑ j, partialD (Y j) i x * partialD (Y i) j x

private def mixedFlux (Y : Vector3) (i : Axis) (x : Space3) : ℝ :=
  ∑ j, (Y j x * partialD (Y i) j x - Y i x * partialD (Y j) j x)

private theorem divergence_mixedFlux {Y : Vector3} (h : ∀ i, EndField (Y i)) (x : Space3) :
    divergence (mixedFlux Y) x = mixedGradient Y x - (divergence Y x)^2 := by
  have hY (i : Axis) := (h i).smooth.differentiable (by simp) x
  have hD (i j : Axis) := ((h i).deriv j).differentiable one_ne_zero x
  have hm (i j : Axis) :
      DifferentiableAt ℝ (fun x => Y j x * partialD (Y i) j x - Y i x * partialD (Y j) j x) x :=
    ((hY j).fun_mul (hD i j)).fun_sub ((hY i).fun_mul (hD j j))
  have hf (i : Axis) : partialD (mixedFlux Y i) i x =
      ∑ j, ((partialD (Y j) i x * partialD (Y i) j x + Y j x * partialD (partialD (Y i) j) i x) -
        (partialD (Y i) i x * partialD (Y j) j x + Y i x * partialD (partialD (Y j) j) i x)) := by
    unfold mixedFlux
    rw [partialD_sum _ (fun j _ => hm i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he₁ := (hY j).fun_mul (hD i j)
    have he₂ := (hY i).fun_mul (hD j j)
    rw [partialD, fderiv_fun_sub he₁ he₂, sub_apply]
    change partialD (fun x => Y j x * partialD (Y i) j x) i x -
      partialD (fun x => Y i x * partialD (Y j) j x) i x = _
    rw [partialD_mul (hY j) (hD i j), partialD_mul (hY i) (hD j j)]
    ring
  have hswap : (∑ i, ∑ j, Y j x * partialD (partialD (Y i) j) i x) =
      ∑ i, ∑ j, Y i x * partialD (partialD (Y j) j) i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [partialD_comm (h j).smooth i j]
  have hprod : (∑ i, ∑ j, partialD (Y i) i x * partialD (Y j) j x) = (divergence Y x)^2 := by
    simp only [divergence, pow_two, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  conv_lhs => unfold divergence
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, hprod, mixedGradient]
  ring

private theorem field_mul_gradient {f g : Function3} (hf : EndField f) (hg : EndField g) (j : Axis) :
    Falls 10 (fun x => f x * partialD g j x) :=
  Falls.mul (d := 3) (e := 7) (f := f) (g := partialD g j) hf.field (hg.gradient j)

private theorem mixedFlux_smooth {Y : Vector3} (h : ∀ i, EndField (Y i)) (i : Axis) :
    ContDiff ℝ 1 (mixedFlux Y i) := by
  have hs (j : Axis) : ContDiff ℝ 1 (Y j) := (h j).smooth.of_le (by norm_num)
  exact ContDiff.sum fun j _ => ((hs j).mul ((h i).deriv j)).sub ((hs i).mul ((h j).deriv j))

private theorem mixedFlux_falls {Y : Vector3} (h : ∀ i, EndField (Y i)) (i : Axis) :
    Falls 10 (mixedFlux Y i) := by
  have hh (j : Axis) : Falls 10 (fun x => Y j x * partialD (Y i) j x - Y i x * partialD (Y j) j x) := by
    have hp := field_mul_gradient (h j) (h i) j
    have hm := field_mul_gradient (h i) (h j) j
    have he (x : Space3) : Y j x * partialD (Y i) j x - Y i x * partialD (Y j) j x =
        Y j x * partialD (Y i) j x + (-1) * (Y i x * partialD (Y j) j x) := by ring
    rw [funext he]
    exact hp.add (hm.scale (-1))
  exact Falls.sum Finset.univ fun j _ => hh j

private theorem mixedGradient_integrable {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (mixedGradient Y) := by
  have hrow (i : Axis) : Falls 14 (fun x => ∑ j, partialD (Y j) i x * partialD (Y i) j x) :=
    Falls.sum Finset.univ fun j _ => Falls.mul (d := 7) (e := 7)
      (f := partialD (Y j) i) (g := partialD (Y i) j) ((h j).gradient i) ((h i).gradient j)
  have hm : Falls 14 (mixedGradient Y) := Falls.sum Finset.univ fun i _ => hrow i
  exact hm.integrable (by decide)

private theorem divergence_sq_integrable {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (fun x => (divergence Y x)^2) := by
  have hd : Falls 7 (divergence Y) := Falls.sum Finset.univ fun i _ => (h i).gradient i
  have hd2 : Falls 14 (fun x => (divergence Y x)^2) := by
    simp only [pow_two]
    exact Falls.mul (d := 7) (e := 7) (f := divergence Y) (g := divergence Y) hd hd
  exact hd2.integrable (by decide)

private theorem mixed_integral_zero {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (fun x => mixedGradient Y x - (divergence Y x)^2) ∧
      (∫ x, mixedGradient Y x - (divergence Y x)^2) = 0 := by
  have hi := (mixedGradient_integrable h).sub' (divergence_sq_integrable h)
  refine ⟨hi, ?_⟩
  have he : divergence (mixedFlux Y) = (fun x => mixedGradient Y x - (divergence Y x)^2) :=
    funext (divergence_mixedFlux h)
  have hv : Integrable (divergence (mixedFlux Y)) := by rw [he]; exact hi
  have hz := divergence_zero (v := mixedFlux Y) (mixedFlux_smooth h) (mixedFlux_falls h) hv
  rwa [he] at hz

private theorem longitudinal_pointwise (Y : Vector3) (x : Space3) :
    (∑ i, ∑ j, (longitudinal Y i j x)^2) =
      2 * longitudinalSquare Y x + 2 * (mixedGradient Y x - (divergence Y x)^2) := by
  norm_num [longitudinal, longitudinalSquare, gradientSquare, mixedGradient, divergence, kr, Axis,
    Fin.sum_univ_succ]
  ring

theorem longitudinalSquare_integrable {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (longitudinalSquare Y) := by
  have hd : Falls 7 (divergence Y) := Falls.sum _ fun i _ => (h i).gradient i
  have hi : Falls 14 (longitudinalSquare Y) := by
    unfold longitudinalSquare
    simp only [pow_two]
    exact (Falls.sum _ (fun j _ => (h j).gradient_decay)).add ((hd.mul hd).scale _)
  exact hi.integrable (by decide)

/-- The squared norm of the trace-free symmetric gradient has integral twice the longitudinal energy. -/
theorem longitudinal_norm_integral {Y : Vector3} (h : ∀ i, EndField (Y i)) :
    Integrable (fun x => ∑ i, ∑ j, (longitudinal Y i j x)^2) ∧
      (∫ x, ∑ i, ∑ j, (longitudinal Y i j x)^2) = 2 * (∫ x, longitudinalSquare Y x) := by
  have hL := longitudinalSquare_integrable h
  obtain ⟨hi, hz⟩ := mixed_integral_zero h
  rw [funext (longitudinal_pointwise Y)]
  exact ⟨(hL.const_mul 2).fun_add (hi.const_mul 2), by
    rw [integral_add (hL.const_mul 2) (hi.const_mul 2), integral_const_mul, integral_const_mul, hz,
      mul_zero, add_zero]⟩

/-- Exact flat kinetic energy of the momentum tensor on the end. -/
theorem flat_kinetic (c : Constants) (z : Label) (p : Potentials) (hp : PotentialEnd p) :
    Integrable (fun x => dot3 (piTensor c z p x) (piTensor c z p x)) ∧
      (∫ x, c.gamma * dot3 (piTensor c z p x) (piTensor c z p x)) =
        (∫ x, tensorSquare z.2.1 x) / 2 + 2 * c.gamma * (∫ x, longitudinalSquare p.Y x) := by
  let f := fun x => dot3 (piTensor c z p x) (piTensor c z p x)
  let g := fun x => ∑ i, ∑ j, z.2.1.val i j x * longitudinal p.Y i j x
  let l := fun x => ∑ i, ∑ j, (longitudinal p.Y i j x)^2
  have hpt (x : Space3) (i j : Axis) : piTensor c z p x i j * piTensor c z p x i j =
      (c.kappa⁻¹)^2 * (z.2.1.val i j x)^2 +
        (2 * c.kappa⁻¹) * (z.2.1.val i j x * longitudinal p.Y i j x) + (longitudinal p.Y i j x)^2 := by
    rw [congrFun (piTensor_longitudinal c z p i j) x]
    ring
  have hsplit : f = fun x => (c.kappa⁻¹)^2 * tensorSquare z.2.1 x + (2 * c.kappa⁻¹) * g x + l x := by
    funext x
    simp only [f, dot3, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, tensorSquare, g, l]
  obtain ⟨hg, hgi⟩ := tt_longitudinal_pair z.2.1 hp.vector
  obtain ⟨hl, hli⟩ := longitudinal_norm_integral hp.vector
  have hq := (tensorSquare_integrable z.2.1).const_mul ((c.kappa⁻¹)^2)
  have hg' := hg.const_mul (2 * c.kappa⁻¹)
  have hfi : (∫ x, f x) = (c.kappa⁻¹)^2 * (∫ x, tensorSquare z.2.1 x) +
      2 * (∫ x, longitudinalSquare p.Y x) := by
    rw [hsplit, integral_add (hq.fun_add hg') hl, integral_add hq hg', integral_const_mul,
      integral_const_mul, hgi, hli, mul_zero, add_zero]
  have hscale : c.gamma * (c.kappa⁻¹)^2 = 1 / 2 := by
    rw [inv_pow, kappa_sq, ← div_eq_mul_inv,
      div_eq_div_iff (mul_ne_zero (by norm_num) (gamma_pos c).ne') (by norm_num)]
    ring
  change Integrable f ∧ (∫ x, c.gamma * f x) = _
  refine ⟨hsplit ▸ (hq.fun_add hg').fun_add hl, ?_⟩
  rw [integral_const_mul, hfi, mul_add, ← mul_assoc, hscale]
  ring

end QG.Geometry
