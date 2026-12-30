import QG.Scalar.Geometry.Spacetime.ScalarDivergence
import QG.Scalar.Geometry.Dirichlet.ScalarEquation

/-! On an open regular slab, the scalar Hamilton equations imply the spacetime wave equation. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical QG.Geometry
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

theorem box_path_eq_zero {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {I : Set ℝ} (hI : IsOpen I) (hSmooth : RegularSlices.SmoothFields lift f I)
    (hStationary : ∀ s ∈ I, Energy.Stationary c (f s) 0 (lift (f s)))
    (hConfig : ∀ s ∈ I, ∀ x,
      let a := lift (f s)
      HasDerivAt (fun u => position (f u) sc x)
        (Hamiltonian.generator c (Energy.data (f s)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 x).phi s)
    {t : ℝ} (ht : t ∈ I) (r : Space3)
    (hMomentum : let a := lift (f t)
      HasDerivAt (fun u => velocity (f u) sc r)
        (Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 r).pi t) :
    box (metricPath c lift f) (scalarPath f) (t, r) = 0 := by
  let g := metricPath c lift f
  let φ := scalarPath f
  let U : Set ScalarModel.Four := I ×ˢ Set.univ
  have hU : IsOpen U := hI.prod isOpen_univ
  have hm (q : ScalarModel.Four) (hq : q ∈ U) :
      (spatialMetric c (f q.1) (lift (f q.1)) q.2).PosDef ∧ 0 < 1 + (lift (f q.1)).2.1 q.2 ∧
        (g q).det < 0 := by
    obtain ⟨hsp, hn, _, hdet⟩ := (hStationary q.1 hq.1).margins q.2
    exact ⟨hsp, hn, by simpa only [g, metricPath, Pi.zero_apply, add_zero] using hdet⟩
  have hφ (q : ScalarModel.Four) (hq : q ∈ U) : ContDiffAt ℝ 2 φ q :=
    (hSmooth.scalar.contDiffAt (hU.mem_nhds hq)).of_le (by simp)
  have hq : (t, r) ∈ U := ⟨ht, Set.mem_univ _⟩
  have hg : DifferentiableAt ℝ g (t, r) :=
    ((contDiffAt_metric_iff (n := 1)).mpr fun i j =>
      ((hSmooth.metric c i j).contDiffAt (hU.mem_nhds hq)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hsym : ∀ᶠ q in 𝓝 (t, r), (g q).IsSymm := mem_of_superset (hU.mem_nhds hq) fun q hq =>
    assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp (hm q hq).1.1)
  have hdet := (hm (t, r) hq).2.2
  have hCurrent := scalarCurrent_differentiableAt hg hdet (hφ _ hq)
  have heTime : (fun s => scalarCurrent g φ 0 (s, r)) =ᶠ[𝓝 t]
      (fun s => -velocity (f s) sc r) := mem_of_superset (hI.mem_nhds ht) fun s hs => by
    have hqs : (s, r) ∈ U := ⟨hs, Set.mem_univ _⟩
    exact scalarCurrent_path_time ((hφ _ hqs).differentiableAt two_ne_zero) (hConfig s hs r)
      (hm _ hqs).1 (hm _ hqs).2.1
  have hTime : d4 (scalarCurrent g φ 0) 0 (t, r) =
      -(Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials (lift (f t)))
        (1 + (lift (f t)).2.1) (lift (f t)).2.2 r).pi := by
    rw [d4_time (hCurrent 0), heTime.deriv_eq]
    exact hMomentum.neg.deriv
  let a := lift (f t)
  let z := Energy.data (f t)
  let J := Hamiltonian.scalarFlow (z.metric c (Energy.potentials a)) z (1 + a.2.1) a.2.2
  have hSpace (i : Axis) : d4 (scalarCurrent g φ i.succ) i.succ (t, r) =
      partialD (J i) i r := by
    have he : (fun x => scalarCurrent g φ i.succ (t, x)) = J i := funext fun x => by
      have hx : (t, x) ∈ U := ⟨ht, Set.mem_univ _⟩
      exact scalarCurrent_path_space ((hφ _ hx).differentiableAt two_ne_zero) (hConfig t ht x)
        (hm _ hx).1 (hm _ hx).2.1 i
    rw [d4_space (hCurrent i.succ), he]
  have hdiv := scalarCurrent_divergence hg hdet hsym (hφ _ hq)
  rw [Fin.sum_univ_succ, hTime] at hdiv
  simp only [hSpace] at hdiv
  change -divergence J r + ∑ i, partialD (J i) i r =
    massElement (g (t, r)) * box g φ (t, r) at hdiv
  rw [divergence, neg_add_cancel] at hdiv
  exact (mul_eq_zero.mp hdiv.symm).resolve_left
    ((Real.sqrt_pos_of_pos (neg_pos.mpr hdet)).ne')

end QG.Scalar.Geometry.ADM

namespace QG.Scalar.Geometry.Dirichlet.PhaseGradient

theorem solves_box {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) {y : Amp}
    {s T : ℝ} {f : ℝ → Amp} (hr : s ≤ G.radius) (hf : solves s G.grad y f T)
    (hSmooth : RegularSlices.SmoothFields B.lift f (Set.Ioo (-T) T))
    {t : ℝ} (ht : t ∈ Set.Ioo (-T) T) (r : Space3) :
    box (metricPath c B.lift f) (scalarPath f) (t, r) = 0 := by
  refine ADM.box_path_eq_zero isOpen_Ioo hSmooth (fun u hu => ?_)
    (fun u hu x => (G.solves_scalar hr hf hu x).1) ht r (G.solves_scalar hr hf ht r).2
  obtain ⟨hb, hs, _⟩ := hf.2 u (Set.Ioo_subset_Icc_self hu)
  exact (B.constrained (f u) ⟨hb.1, hb.2.trans_le (hr.trans G.subset)⟩ hs).1

end QG.Scalar.Geometry.Dirichlet.PhaseGradient
