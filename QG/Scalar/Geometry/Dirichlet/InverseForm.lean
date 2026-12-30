import QG.Scalar.Geometry.Dirichlet.InverseDensity
import QG.Scalar.Geometry.Dirichlet.InverseStability
import QG.Scalar.Geometry.Dirichlet.Weighted
import QG.Canonical.RegularPoint
import QG.Canonical.PlaneMargins
import QG.Canonical.CarrierLabels
import QG.Boson.Labels
import QG.Canonical.MixedPlane

/-! The vacuum mixed Hessian of the canonical first-order action. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

/-- Scalar-gradient pairing in the spatial Euclidean frame. -/
def flatScalarPair (u v : Function3) (x : Space3) : ℝ :=
  ∑ i, partialD u i x * partialD v i x

/-- Pairing of the trace-free symmetric gradients in the spatial Euclidean frame. -/
def flatVectorPair (Y V : Vector3) (x : Space3) : ℝ :=
  ∑ i, ∑ j, longitudinal Y i j x * longitudinal V i j x

/-- The polarized quadratic density at the vacuum. -/
def flatMixedDensity (c : Constants) (v w : Aux) (x : Space3) : ℝ :=
  2 * c.gamma * flatVectorPair v.1.2 w.1.2 x +
    flatVectorPair v.1.2 w.2.2 x + flatVectorPair v.2.2 w.1.2 x -
    c.gamma⁻¹ * flatScalarPair v.1.1 w.1.1 x -
    (2 / c.gamma) * (flatScalarPair v.1.1 w.2.1 x + flatScalarPair v.2.1 w.1.1 x)

abbrev WeightedAux := Unknown 5 × Unknown 5

private def readAux (a : WeightedAux) : Aux :=
  Energy.aux (readPotential a.1) (readPotential a.2)

private theorem readAux_affine (a v : WeightedAux) (t : ℝ) :
    readAux (a + t • v) = readAux a + t • readAux v := by
  simp only [readAux, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    readPotential_affine, Energy.aux]
  rfl

private theorem liftVariation {v : Aux} (hv : QG.ScalarModel.variation v) :
    ∃ u : WeightedAux, readAux u = v := by
  have hp : CompactPotential (Energy.potentials v) :=
    ⟨hv _ (by simp [auxFields, Energy.potentials]), fun i => by
      apply hv
      simp only [Energy.potentials, auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)⟩
  have hm : CompactPotential (Energy.multipliers v) :=
    ⟨hv _ (by simp [auxFields, Energy.multipliers]), fun i => by
      apply hv
      simp only [Energy.multipliers, auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inr ⟨i, rfl⟩⟩
  obtain ⟨p, hp⟩ := hp.lift 5
  obtain ⟨m, hm⟩ := hm.lift 5
  exact ⟨(p, m), by simp only [readAux, hp, hm]; rfl⟩

private def weightedDensity (c : Constants) (a : WeightedAux) : Function3 :=
  firstDensity c flatData (readPotential a.1) (readPotential a.2)

private theorem weightedDecay (c : Constants) : Decay 14 (weightedDensity c) := by
  let Z := fun _ : WeightedAux => (0 : FreeData 5)
  have hp := fieldBounds_of_analytic (Z := Z) (P := Prod.fst) rfl rfl
    analyticAt_const analyticAt_fst
  have hm := fieldBounds_of_analytic (Z := Z) (P := Prod.snd) rfl rfl
    analyticAt_const analyticAt_snd
  exact firstDensity_decay hp c (m := readPotential ∘ Prod.snd) hm.u hm.Y

private theorem weightedSecond_diag (c : Constants) (a : WeightedAux) (x : Space3) :
    fderiv ℝ (fderiv ℝ (fun a => weightedDensity c a x)) 0 a a =
      2 * flatAuxDensity c (readPotential a.1) (readPotential a.2) x := by
  have h := iteratedDeriv_ray ((weightedDecay c).eval x) a 2
  rw [iteratedFDeriv_two_apply] at h
  rw [← h]
  have he := flat_firstDensity_rayCoeff c a.1 a.2 x
  change iteratedDeriv 2 (fun t => weightedDensity c (t • a) x) 0 / (↑(Nat.factorial 2) : ℝ) = _ at he
  norm_num at he
  linarith only [he]

private theorem partialD_read_add (a b : Unknown 5) (i : Axis) (x : Space3) :
    partialD (readPotential (a + b)).u i x =
      partialD (readPotential a).u i x + partialD (readPotential b).u i x := by
  have h := congrArg Potentials.u (readPotential_affine a b 1)
  simp only [one_smul] at h
  rw [h]
  unfold partialD
  rw [fderiv_add ((readPotential_smooth a).1.differentiable (by norm_num) x)
    ((readPotential_smooth b).1.differentiable (by norm_num) x), add_apply]

private theorem longitudinal_read_add (a b : Unknown 5) (i j : Axis) (x : Space3) :
    longitudinal (readPotential (a + b)).Y i j x =
      longitudinal (readPotential a).Y i j x + longitudinal (readPotential b).Y i j x := by
  have h := congrArg Potentials.Y (readPotential_affine a b 1)
  simp only [one_smul] at h
  rw [h]
  have hd (i j : Axis) : partialD (((readPotential a).Y + (readPotential b).Y) j) i x =
        partialD ((readPotential a).Y j) i x + partialD ((readPotential b).Y j) i x := by
    change partialD ((readPotential a).Y j + (readPotential b).Y j) i x = _
    unfold partialD
    rw [fderiv_add (((readPotential_smooth a).2 j).differentiable (by norm_num) x)
      (((readPotential_smooth b).2 j).differentiable (by norm_num) x), add_apply]
  simp only [longitudinal, divergence, hd, Finset.sum_add_distrib]
  ring

private theorem flatAuxDensity_polarize (c : Constants) (a b : WeightedAux) (x : Space3) :
    flatAuxDensity c (readPotential (a + b).1) (readPotential (a + b).2) x -
      flatAuxDensity c (readPotential a.1) (readPotential a.2) x -
      flatAuxDensity c (readPotential b.1) (readPotential b.2) x =
      flatMixedDensity c (readAux a) (readAux b) x := by
  simp only [flatAuxDensity, flatMixedDensity, flatScalarPair, flatVectorPair, readAux,
    Energy.aux, Prod.fst_add, Prod.snd_add, gradientSquare, partialD_read_add,
    longitudinal_read_add, add_sq, add_mul, mul_add, Finset.sum_add_distrib]
  have hscalar :
      (∑ i, partialD (readPotential b.2).u i x * partialD (readPotential a.1).u i x) =
        ∑ i, partialD (readPotential a.1).u i x * partialD (readPotential b.2).u i x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_comm (longitudinal (readPotential b.2).Y _ _ _) (longitudinal (readPotential a.1).Y _ _ _),
    mul_comm (longitudinal (readPotential a.2).Y _ _ _) (longitudinal (readPotential b.1).Y _ _ _),
    mul_assoc, ← Finset.mul_sum, div_eq_mul_inv]
  rw [hscalar]
  ring

private theorem weightedSecond_mixed (c : Constants) (a b : WeightedAux) (x : Space3) :
    fderiv ℝ (fderiv ℝ (fun a => weightedDensity c a x)) 0 a b =
      flatMixedDensity c (readAux a) (readAux b) x := by
  let T := fderiv ℝ (fderiv ℝ (fun a => weightedDensity c a x)) 0
  have hcd : ContDiffAt ℝ 2 (fun a => weightedDensity c a x) 0 :=
    ((weightedDecay c).eval x).contDiffAt
  have hsym : T b a = T a b := (hcd.isSymmSndFDerivAt (by simp)).eq b a
  have hsum : T (a+b) (a+b) = T a a + T a b + T b a + T b b := by
    simp only [map_add, add_apply]
    ring
  have ha := weightedSecond_diag c a x
  have hb := weightedSecond_diag c b x
  have hab := weightedSecond_diag c (a+b) x
  change T a a = _ at ha
  change T b b = _ at hb
  change T (a+b) (a+b) = _ at hab
  change T a b = _
  linarith only [hsum, hsym, ha, hb, hab, flatAuxDensity_polarize c a b x]

private theorem weightedSecond_integral (c : Constants) (a b : WeightedAux) :
    Integrable (flatMixedDensity c (readAux a) (readAux b)) ∧
      fderiv ℝ (fderiv ℝ (fun u => ∫ x, weightedDensity c u x)) 0 a b =
        ∫ x, flatMixedDensity c (readAux a) (readAux b) x := by
  have h := (weightedDecay c).integral_variation (by norm_num) (![a,b] : Fin 2 → WeightedAux)
  have he : QG.Geometry.variation (weightedDensity c) (![a,b] : Fin 2 → WeightedAux) =
      flatMixedDensity c (readAux a) (readAux b) := by
    funext x
    simp only [QG.Geometry.variation, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact weightedSecond_mixed c a b x
  rw [he, iteratedFDeriv_two_apply] at h
  exact h

private theorem mixed_line_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u d : E) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (t • u + s • d)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) 0 u d := by
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hlim : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hu.continuousAt.tendsto
  have hInner : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (t • u + s • d))
      (fderiv ℝ f (t • u) d) 0 := by
    filter_upwards [hlim.eventually (hf.eventually (by simp))] with t ht
    have hs : HasDerivAt (fun s : ℝ => t • u + s • d) d 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (t • u)
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
  have hF : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hOuter : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • u) d)
      (fderiv ℝ (fderiv ℝ f) 0 u d) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).clm_apply (hasDerivAt_const 0 d)
  exact (hOuter.congr_of_eventuallyEq (hInner.mono fun _ ht => ht.deriv)).deriv

private theorem effective_zero (c : Constants) : energyData c 0 = 0 := by
  rw [energyData, QG.Boson.amplitude_zero_label, toEnergy]
  funext k
  simp [weightedAmp]

private theorem stationary_vacuum (c : Constants) : Energy.Stationary c (energyData c 0) 0 0 := by
  obtain ⟨r, hr, _, h⟩ := weightedLift_stationary c
  simpa only [weightedLift_origin] using h 0 ((smallData_nhds hr).self_of_nhds)

private theorem flatData_energy (c : Constants) : Energy.data (energyData c 0) = flatData := by
  rw [Energy.data_energyData, ← readData_include 5, map_zero]
  rfl

private theorem compact_plane_agreement (c : Constants) {v w : Aux} (hv : QG.ScalarModel.variation v)
    (hw : QG.ScalarModel.variation w) {a b : WeightedAux} (ha : readAux a = v) (hb : readAux b = w) :
    (fun p : ℝ × ℝ => Energy.action c 0 0 (p.1 • v + p.2 • w)) =ᶠ[𝓝 0]
      (fun p : ℝ × ℝ => ∫ x, weightedDensity c (p.1 • a + p.2 • b) x) := by
  have hs := stationary_vacuum c
  have hy := CarrierLabels.smoothLabels c 0
  have hr := Energy.regularPoint_of_stationary hs hy
  filter_upwards [(hs.planes v w hv hw).1, Energy.plane_margins hr hv hw] with p hf hm
  have hreg := Energy.regularPoint_of_stationary_two_variations hs hy hv hw p.1 p.2 hm
  have he := Energy.action_eq_first hreg hf
  have hread : readAux (p.1 • a + p.2 • b) = p.1 • v + p.2 • w := by
    have hzero : readAux (0 : WeightedAux) = 0 := by
      simp [readAux, readPotential, Energy.aux]
      rfl
    have hleft := readAux_affine (0 : WeightedAux) a p.1
    simp only [zero_add, hzero, ha] at hleft
    rw [readAux_affine, hleft, hb]
  have hsource (x : Space3) :
      Energy.source c (energyData c 0) 0 (p.1 • v + p.2 • w) x = 0 :=
    Energy.source_off c (energyData c 0) 0 _ x rfl
  simp only [zero_add, flatData_energy] at he
  simp only [hsource, add_zero] at he
  rw [← effective_zero c, he]
  congr 1
  rw [← hread]
  rfl

/-- The exact canonical vacuum Hessian on compact smooth auxiliary variations. -/
theorem vacuum_mixed_hessian (c : Constants) {v w : Aux} (hv : QG.ScalarModel.variation v)
    (hw : QG.ScalarModel.variation w) :
    Integrable (flatMixedDensity c v w) ∧
      auxiliaryHessian (Energy.action c 0 0) 0 v w = ∫ x, flatMixedDensity c v w x := by
  obtain ⟨a, ha⟩ := liftVariation hv
  obtain ⟨b, hb⟩ := liftVariation hw
  obtain ⟨hi, he⟩ := weightedSecond_integral c a b
  have hplane := compact_plane_agreement c hv hw ha hb
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hplane
  have hc : (fun t : ℝ => deriv (fun s : ℝ => Energy.action c 0 0 (t • v + s • w)) 0) =ᶠ[𝓝 0]
      fun t : ℝ => deriv (fun s : ℝ => ∫ x, weightedDensity c (t • a + s • b) x) 0 := by
    filter_upwards [hU] with t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV] with s hs
    exact @hUV (t, s) ⟨ht, hs⟩
  rw [ha, hb] at hi he
  refine ⟨hi, ?_⟩
  have han := ((weightedDecay c).integral (by norm_num)).2
  simp only [auxiliaryHessian, zero_add]
  exact hc.deriv_eq.trans ((mixed_line_derivatives han.contDiffAt a b).trans he)

end QG.Scalar.Geometry
