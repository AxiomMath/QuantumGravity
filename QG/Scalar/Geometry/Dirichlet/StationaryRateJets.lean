import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import QG.Scalar.Geometry.Dirichlet.AuxSpatialJets
import QG.Scalar.Geometry.MassVariation.FreeSpatialJets
import QG.Scalar.Geometry.Dirichlet.HamiltonianRateJets
import QG.Scalar.Geometry.Dirichlet.FieldFinite

/-! Physical spatial jet bounds for the actual stationary ADM Hamiltonian vector. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem partial_jet {p : ℝ≥0∞} {f : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (i : Axis) (s : ℕ)
    (h : ∀ l : List Axis, l ≠ [] → MemLp (spatialDerivative f l) p volume) :
    SpatialLpJets p s (partialD f i) := by
  refine ⟨fun n => partialD_smooth (hf (n + 1)) i, fun l _ => ?_⟩
  simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
    h (l ++ [i]) (by simp)

private theorem auxiliarySlot_jet {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : inBall B.radius y) (hs : SmoothEnergy y) (i : AuxiliarySlot) :
    (∀ s, SpatialLpJets ∞ s (auxiliarySlot (B.lift y) i)) ∧
    (∀ j s, SpatialLpJets 2 s (partialD (auxiliarySlot (B.lift y) i) j)) := by
  let a := B.lift y
  have hh (n : ℕ) : ContDiff ℝ n (auxiliarySlot a i) :=
    ((B.constrained y hy hs).1.regular _ (auxiliarySlot_mem a i)).1 n
  constructor
  · intro s
    refine ⟨hh, fun l _ => ?_⟩
    obtain ⟨u, hu⟩ := B.auxiliary_spatial_jets hy hs i l
    rw [← hu]
    let f := scalarDerivativeBCF [] (by simp) u
    exact memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
      (.of_forall f.norm_coe_le_norm)
  · intro j s
    apply partial_jet hh j s
    intro l hn
    cases l with
    | nil => exact (hn rfl).elim
    | cons k l =>
        obtain ⟨u, hu⟩ := B.auxiliary_spatial_jets hy hs i l
        change MemLp (partialD (spatialDerivative (auxiliarySlot a i) l) k) 2 volume
        rw [← hu]
        exact (Lp.memLp (rateValue (gradientRate k u))).ae_eq (gradientRate_ae k u)

private theorem position_jet {y : Amp} (hy : SmoothEnergy y) (i : Component) (s : ℕ) :
    SpatialLpJets ∞ s (position y i) :=
  ⟨fun n => position_smooth_order hy i n, fun l _ => (free_spatial_jets hy i l).1.1⟩

private theorem position_gradient_jet {y : Amp} (hy : SmoothEnergy y) (i : Component)
    (j : Axis) (s : ℕ) : SpatialLpJets 2 s (partialD (position y i) j) :=
  partial_jet (fun n => position_smooth_order hy i n) j s
    (fun l hl => (free_spatial_jets hy i l).1.2 hl)

private theorem velocity_jet {y : Amp} (hy : SmoothEnergy y) (i : Component) (s : ℕ) :
    SpatialLpJets 2 s (velocity y i) ∧ SpatialLpJets ∞ s (velocity y i) :=
  ⟨⟨fun n => velocity_smooth_order hy i n, fun l _ => (free_spatial_jets hy i l).2.2⟩,
    ⟨fun n => velocity_smooth_order hy i n, fun l _ => (free_spatial_jets hy i l).2.1⟩⟩

private theorem metric_gradient_jet {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) {s : ℕ} {k i j : Axis}
    (hu : SpatialLpJets ∞ (s + 1) a.1.1)
    (hud : SpatialLpJets 2 s (partialD a.1.1 k)) :
    SpatialLpJets 2 s (entryD (spatialMetric c y a) k i j) := by
  have hq := position_jet hy (tt i j) (s + 1)
  have he : entryD (spatialMetric c y a) k i j = fun x =>
      kr i j * partialD a.1.1 k x + c.kappa * partialD (position y (tt i j)) k x := by
    funext x
    have hu' := (hu.smooth 1).differentiable one_ne_zero x
    have hq' := (hq.smooth 1).differentiable one_ne_zero x
    have hd := (((hu'.hasFDerivAt.const_add (1 : ℝ)).mul_const (kr i j)).add
      (hq'.hasFDerivAt.const_mul c.kappa)).fderiv
    change fderiv ℝ (fun r => (1 + a.1.1 r) * kr i j + c.kappa * position y (tt i j) r) x (axis k) = _
    have he := DFunLike.congr_fun hd (axis k)
    simpa only [Pi.add_def, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, partialD] using he
  rw [he]
  exact (hud.scale (kr i j)).add ((position_gradient_jet hy (tt i j) k s).scale c.kappa)

private theorem momentum_jet {p : ℝ≥0∞} {c : Constants} {y : Amp} {a : Aux} {s : ℕ}
    (hV : ∀ i j, SpatialLpJets p s (partialD (a.1.2 i) j))
    {i j : Axis} (hP : SpatialLpJets p s (velocity y (tt i j))) :
    SpatialLpJets p s (fun x => spatialMomentum c y a x i j) := by
  simp only [spatialMomentum, Matrix.of_apply]
  exact (((hP.divConst _).add (hV i j)).add (hV j i)).sub
    ((SpatialLpJets.sum _ fun k _ => hV k k).scale (2 / 3 * kr i j))

/-- The uniform positive metric range is fixed by one smaller entrance ball.
All tensor rate input jets hold on the realized stationary graph. -/
theorem StationaryEnergy.hamiltonian_rate_bounds {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, ∀ {y : Amp}, inBall B.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      let a := B.lift y
      let z := Energy.data y
      HamiltonianRateJetBounds (z.metric c (Energy.potentials a))
        (z.momentum c (Energy.potentials a)) (1 + a.2.1) a.2.2 z.pi (partialD z.phi) := by
  obtain ⟨r, hr, K, hK, hpos, hvalues⟩ := compact_baseDensityValues c
  refine ⟨r, hr, ?_⟩
  intro y hy hs hsmall a z
  have hu (s : ℕ) : SpatialLpJets ∞ s a.1.1 :=
    (auxiliarySlot_jet B hy hs (false, none)).1 s
  have hud (j : Axis) (s : ℕ) : SpatialLpJets 2 s (partialD a.1.1 j) :=
    (auxiliarySlot_jet B hy hs (false, none)).2 j s
  have hY (i j : Axis) (s : ℕ) : SpatialLpJets 2 s (partialD (a.1.2 i) j) :=
    (auxiliarySlot_jet B hy hs (false, some i)).2 j s
  have hYb (i j : Axis) (s : ℕ) : SpatialLpJets ∞ s (partialD (a.1.2 i) j) :=
    ((auxiliarySlot_jet B hy hs (false, some i)).1 (s + 1)).diff j
  have hN (s : ℕ) : SpatialLpJets ∞ s (1 + a.2.1) :=
    (SpatialLpJets.constant s 1).add ((auxiliarySlot_jet B hy hs (true, none)).1 s)
  have hNd (j : Axis) : partialD (1 + a.2.1) j = partialD a.2.1 j := by
    funext x
    have haux : DifferentiableAt ℝ a.2.1 x :=
      ((auxiliarySlot_jet B hy hs (true, none)).1 0).smooth 1 |>.differentiable one_ne_zero x
    exact DFunLike.congr_fun (haux.hasFDerivAt.const_add (1 : ℝ)).fderiv (axis j)
  have hv (x : Space3) : (baseDensityValues c y a x).coords ∈ K := hvalues y _ hs hsmall x
  have hn : K.Nonempty := ⟨_, hv 0⟩
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hn valueCoord_det_continuous.continuousOn
  refine ⟨?_, fun k i j => metric_gradient_jet hs (hu 4) (hud k 3),
    ⟨_, hpos w hw, fun x => hmin (hv x)⟩, hN 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    change SpatialLpJets ∞ 3 (fun x => (1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x)
    simpa only [mul_comm (kr i j)] using (((SpatialLpJets.constant 3 1).add (hu 3)).scale (kr i j)).add
      ((position_jet hs (tt i j) 3).scale c.kappa)
  · intro i j
    rw [hNd]
    exact ((auxiliarySlot_jet B hy hs (true, none)).2 j 3).diff i
  · exact fun i => (auxiliarySlot_jet B hy hs (true, some i)).1 3
  · exact fun i j => (auxiliarySlot_jet B hy hs (true, some i)).2 j 3
  · rw [Energy.momentum_data]
    exact fun i j => momentum_jet (fun i j => hY i j 3) (velocity_jet hs (tt i j) 3).1
  · rw [Energy.momentum_data]
    exact fun i j => momentum_jet (fun i j => hYb i j 2) (velocity_jet hs (tt i j) 2).2
  · exact (velocity_jet hs sc 2).1
  · exact (velocity_jet hs sc 2).2
  · exact fun i => position_gradient_jet hs sc i 2
  · exact fun i => (position_jet hs sc 3).diff i

end QG.Scalar.Geometry.Dirichlet
