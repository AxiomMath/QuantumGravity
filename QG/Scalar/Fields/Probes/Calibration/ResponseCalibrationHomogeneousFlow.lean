import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPowerPropagation
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowEnergy

/-! The literal calibration orbit preserves each homogeneous integer energy graph
under the uniform relative commutator bound on the common free-energy cuts. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Fields Recognition Canonical.RadialDelay QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)

private theorem energyProjection_norm_le {H : Hilbert} (E : Spectrum H)
    {s : Set ℝ} (hs : MeasurableSet s) : ‖E.P s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul]
  exact (fromSpectral E).toEvents.contract hs v

private theorem energyProjection_tendsto {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    (v : H.E) : Tendsto (fun n : ℕ => E.P (Ico 0 (n : ℝ)) v) atTop (𝓝 v) := by
  simp_rw [← boundedInd E measurableSet_Ico]
  apply (graphByCuts (S := E) (l := atTop) (f := 1) (v := v)
    bbOne.1 (fun _ => indBB measurableSet_Ico) ?_ ?_).mp (graphOne E v)
  · exact Eventually.of_forall fun n => ae_of_all _ fun e => by
      by_cases he : e ∈ Ico 0 (n : ℝ) <;> simp [ind, he]
  · filter_upwards [positiveAE hE v] with e he
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_gt e
    filter_upwards [eventually_ge_atTop n] with m hm
    simp [ind, he, hn.trans_le (Nat.cast_le.mpr hm)]

private theorem energyCompression_exp_tendsto {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (A : Op H) (hA : IsSelfAdjoint A) (t : ℝ) (v : H.E) :
    Tendsto (fun n : ℕ => exp (t • (Complex.I •
      (E.P (Ico 0 (n : ℝ)) * A * E.P (Ico 0 (n : ℝ))))) v)
      atTop (𝓝 (exp (t • (Complex.I • A)) v)) := by
  let Q (n : ℕ) := E.P (Ico 0 (n : ℝ))
  let T (n : ℕ) := Q n * A * Q n
  have hQ (n : ℕ) : ‖Q n‖ ≤ 1 := energyProjection_norm_le E measurableSet_Ico
  have hT (n : ℕ) : IsSelfAdjoint (T n) := by
    simp only [IsSelfAdjoint, T, star_mul, (E.symm _ measurableSet_Ico).star_eq,
      hA.star_eq, mul_assoc, Q]
  have hBound (n : ℕ) : ‖T n‖ ≤ ‖A‖ := calc
    _ ≤ ‖Q n * A‖ * ‖Q n‖ := norm_mul_le _ _
    _ ≤ (‖Q n‖ * ‖A‖) * ‖Q n‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by gcongr <;> exact hQ n
    _ = _ := by rw [one_mul, mul_one]
  have hP := energyProjection_tendsto E hE
  have hStrong (u : H.E) : Tendsto (fun n => T n u) atTop (𝓝 (A u)) :=
    tendsto_apply_of_uniform_bound hQ (A.continuous.continuousAt.tendsto.comp (hP u)) (hP (A u))
  let G := BoundedInteraction.Group.exponentialGroup (0 : Op H) (IsSelfAdjoint.zero _)
  have h := BoundedInteraction.Group.orbit_tendsto (fun _ => G) G T A (C := ‖A‖₊)
    hBound (fun _ _ => tendsto_const_nhds) hStrong t v
  simpa only [G, BoundedInteraction.Group.orbit_exponentialGroup _ _ (IsSelfAdjoint.zero _) hA,
    BoundedInteraction.Group.orbit_exponentialGroup _ _ (IsSelfAdjoint.zero _) (hT _),
    zero_add, T, Q] using h

private theorem colour_prefix_exp_tendsto {c : Constants} {x : Realized c}
    {K : ℕ → Op x.H} {i : ℕ} (hK : ∀ d, Row x d (K d)) (C : Colour K i)
    (t : ℝ) (v : x.H.E) :
    Tendsto (fun m => exp (t • (Complex.I • generator K i m)) v) atTop (𝓝 (C.run t v)) := by
  let U (m : ℕ) := (BoundedInteraction.Group.exponentialGroup (generator K i m)
    (generator_self hK i m)).U t
  have hFix (m : ℕ) : past x i m (past x i m v) = past x i m v :=
    DFunLike.congr_fun (past_projection x i m).2 v
  have hEq (m : ℕ) : U m (past x i m v) = C.run t (past x i m v) :=
    (C.orbit m t (past x i m v) (hFix m)).symm
  change Tendsto (fun m => U m v) atTop (𝓝 (C.run t v))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hDist (m : ℕ) : dist (U m v) (C.run t v) ≤ 2 * dist (past x i m v) v := calc
    _ ≤ dist (U m v) (U m (past x i m v)) + dist (U m (past x i m v)) (C.run t v) :=
      dist_triangle _ _ _
    _ = _ := by rw [(U m).isometry.dist_eq, hEq m, (C.run t).isometry.dist_eq, dist_comm v, two_mul]
  exact squeeze_zero (fun _ => dist_nonneg) hDist (by
    simpa only [dist_self, mul_zero] using ((past_tendsto x i v).dist
      (tendsto_const_nhds (x := v))).const_mul 2)

private theorem energyPower_measurable (p : ℕ) : Measurable (fun e : ℝ => ((e^p : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const p)

private def energyPowerCut (p n : ℕ) : ℝ → ℂ :=
  responseCalibrationRowEnergySymbol n ^ p

private theorem energyPowerCut_borel (p n : ℕ) : IsBoundedBorel (energyPowerCut p n) := by
  induction p with
  | zero => exact bbOne
  | succ p ih =>
    rw [energyPowerCut, pow_succ]
    exact bbMul ih (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg n))

private theorem bounded_energyPowerCut {H : Hilbert} (E : Spectrum H) (p n : ℕ) :
    E.bounded (energyPowerCut p n) = E.bounded (responseCalibrationRowEnergySymbol n) ^ p := by
  induction p with
  | zero =>
    ext v
    simpa only [energyPowerCut, pow_zero, one_apply_eq_self] using boundedOne E v
  | succ p ih =>
    ext v
    rw [pow_succ', mul_apply_eq_comp, ← ih,
      boundedMul E (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg n))
        (energyPowerCut_borel p n)]
    rw [energyPowerCut, pow_succ']
    rfl

private theorem energyPowerCut_apply {p n : ℕ} (hp : 0 < p) (e : ℝ) :
    energyPowerCut p n e = (Icc 0 (n : ℝ)).indicator (fun e : ℝ => ((e^p : ℝ) : ℂ)) e := by
  by_cases he : e ∈ Icc 0 (n : ℝ)
  · simp [energyPowerCut, responseCalibrationRowEnergySymbol, he]
  · simp [energyPowerCut, responseCalibrationRowEnergySymbol, he, hp.ne']

private theorem energyPowerCut_le {H : Hilbert} (E : Spectrum H) {p : ℕ} (hp : 0 < p)
    {v w : H.E} (hw : Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) v w) (n : ℕ) :
    ‖E.bounded (energyPowerCut p n) v‖ ≤ ‖w‖ := by
  have h := graphBounded E (energyPowerCut_borel p n) v
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [graphNorm E (energyPowerCut_borel p n).1 h, graphNorm E (energyPower_measurable p) hw]
  refine integral_mono ((E.domain _ (energyPowerCut_borel p n).1 v).mp h.choose)
    ((E.domain _ (energyPower_measurable p) v).mp hw.choose) (fun e => ?_)
  rw [energyPowerCut_apply hp]
  by_cases he : e ∈ Icc 0 (n : ℝ) <;> simp [he]

private theorem energyPowerCut_nest_le {H : Hilbert} (E : Spectrum H) {p m n : ℕ}
    (hp : 0 < p) (hmn : m ≤ n) (v : H.E) :
    ‖E.bounded (energyPowerCut p m) v‖ ≤ ‖E.bounded (energyPowerCut p n) v‖ := by
  have hEq : ind (Icc 0 (m : ℝ)) * energyPowerCut p n = energyPowerCut p m := by
    ext e
    simp only [Pi.mul_apply, energyPowerCut_apply hp]
    by_cases he : e ∈ Icc 0 (m : ℝ)
    · have hEn : e ∈ Icc 0 (n : ℝ) := ⟨he.1, he.2.trans (Nat.cast_le.mpr hmn)⟩
      simp [ind, he, hEn]
    · simp [ind, he]
  rw [← hEq, ← boundedMul E (indBB measurableSet_Icc) (energyPowerCut_borel p n),
    boundedInd E measurableSet_Icc]
  exact (fromSpectral E).toEvents.contract measurableSet_Icc _

private theorem energyPower_graph_of_cut_bounds {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {p : ℕ} (hp : 0 < p) {v : H.E} {C : ℝ}
    (hCut : ∀ n, ‖E.bounded (energyPowerCut p n) v‖ ≤ C) :
    ∃ w, Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) v w ∧ ‖w‖ ≤ C := by
  apply graphOfCutBound (l := atTop) (energyPower_measurable p) (fun n => (energyPowerCut_borel p n).1)
  · filter_upwards [positiveAE hE v] with e he
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_gt e
    filter_upwards [eventually_ge_atTop n] with m hm
    have heM : e ∈ Icc 0 (m : ℝ) := ⟨he, hn.le.trans (Nat.cast_le.mpr hm)⟩
    rw [energyPowerCut_apply hp, Set.indicator_of_mem heM]
  · exact Frequently.of_forall fun n => ⟨_, graphBounded E (energyPowerCut_borel p n) v, hCut n⟩

/-- A single bound, uniform in both the free-energy cut and the finite prefix,
propagates the homogeneous integer free-energy graph at either sign of time. -/
theorem Colour.homogeneousEnergyPower_of_relative_commutator {c : Constants} {x : Realized c}
    {K : ℕ → Op x.H} {i : ℕ} (hK : ∀ d, Row x d (K d)) (G : Colour K i)
    {p : ℕ} (hp : 0 < p) {C : ℝ}
    (hComm : ∀ (N m : ℕ) (u : x.H.E),
      let E := x.F.energy
      let Q := E.P (Ico 0 (N : ℝ))
      let D := E.bounded (responseCalibrationRowEnergySymbol N)
      let A := Q * generator K i m * Q
      ‖(D^p * A - A * D^p) u‖ ≤ C * ‖(D^p) u‖)
    (t : ℝ) {v w : x.H.E} (hw : Graph (x.F.energy.mult (fun e => ((e^p : ℝ) : ℂ))) v w) :
    ∃ z, Graph (x.F.energy.mult (fun e => ((e^p : ℝ) : ℂ))) (G.run t v) z ∧
      ‖z‖ ≤ Real.exp (C * |t|) * ‖w‖ := by
  let E := x.F.energy
  have hE : E.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  let D (N : ℕ) := E.bounded (energyPowerCut p N)
  let Q (N : ℕ) := E.P (Ico 0 (N : ℝ))
  let A (N m : ℕ) := Q N * generator K i m * Q N
  have hA (N m : ℕ) : IsSelfAdjoint (A N m) := by
    simp only [IsSelfAdjoint, A, Q, star_mul, (E.symm _ measurableSet_Ico).star_eq,
      (generator_self hK i m).star_eq, mul_assoc]
  have hBound (N m : ℕ) : ‖D N (exp (t • (Complex.I • A N m)) v)‖ ≤
      Real.exp (C * |t|) * ‖w‖ := by
    have h := wickVertexDyadic_boundedFlow_cutoffBound (A N m) (hA N m) (D N)
      (fun u => by
        have h := hComm N m u
        dsimp only at h
        simpa only [D, A, Q, E, bounded_energyPowerCut, sub_apply, mul_apply_eq_comp] using h) t v
    rw [← Complex.real_smul, smul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left (energyPowerCut_le E hp hw N) (Real.exp_nonneg _))
  have hPrefix (m : ℕ) : ∃ z, Graph (E.mult (fun e => ((e^p : ℝ) : ℂ)))
      (exp (t • (Complex.I • generator K i m)) v) z ∧ ‖z‖ ≤ Real.exp (C * |t|) * ‖w‖ := by
    apply energyPower_graph_of_cut_bounds E hE hp
    intro j
    apply le_of_tendsto (((D j).continuous.tendsto _).comp
      (energyCompression_exp_tendsto E hE _ (generator_self hK i m) t v)).norm
    filter_upwards [eventually_ge_atTop j] with N hN
    exact (energyPowerCut_nest_le E hp hN _).trans (hBound N m)
  apply energyPower_graph_of_cut_bounds E hE hp
  intro j
  apply le_of_tendsto (((D j).continuous.tendsto _).comp (colour_prefix_exp_tendsto hK G t v)).norm
  refine Eventually.of_forall fun m => ?_
  obtain ⟨_, hz, hNorm⟩ := hPrefix m
  exact (energyPowerCut_le E hp hz j).trans hNorm

/-- Apply the integer graph bound to the installed Einstein table and its
actual colour orbit on the physical free spectrum. -/
theorem Calibration.einsteinColour_homogeneousEnergyPower {c : Constants} {W : Windows}
    {start cap : ℝ} {first : ℕ} {L : ℕ → ℝ} {hL : ∀ j, 0 < L j}
    (P : Calibration c W start cap first (einsteinTable c L hL))
    (i : ℕ) {p : ℕ} (hp : 0 < p) {C : ℝ}
    (hComm : ∀ (N m : ℕ) (u : (base c).H.E),
      let x := base c
      let E := x.F.energy
      let Q := E.P (Ico 0 (N : ℝ))
      let D := E.bounded (responseCalibrationRowEnergySymbol N)
      let A := Q * ParticleCalibration.generator (dyad x W start cap first (einsteinTable c L hL)) i m * Q
      ‖(D^p * A - A * D^p) u‖ ≤ C * ‖(D^p) u‖)
    (t : ℝ) {v w : (base c).H.E}
    (hw : Graph ((base c).F.energy.mult (fun e => ((e^p : ℝ) : ℂ))) v w) :
    ∃ z, Graph ((base c).F.energy.mult (fun e => ((e^p : ℝ) : ℂ))) ((P.colour i).run t v) z ∧
      ‖z‖ ≤ Real.exp (C * |t|) * ‖w‖ :=
  (P.colour i).homogeneousEnergyPower_of_relative_commutator P.row hp hComm t hw

end QG.Scalar.Scattering.ParticleCalibration
