import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction
import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

/-! Finite-occupation compressions of the full signed collision evolution. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel BoundedInteraction

open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A)

private abbrev countCut (x : Realized c) (N : ℕ) : Op x.H :=
  x.F.number.P (Iic (N : ℝ))

private def ordinaryCountCompression (D : ℝ) (N : ℕ) : Op x.H :=
  countCut x N * h.ordinaryBandOperator D * countCut x N

/-- The full compression on the joint lab-energy and occupation cut. -/
def fullBandCompression (D : ℝ) (N : ℕ) : Op x.H :=
  h.baseOneStepLift.compression D N + countCut x N * h.ordinaryBandOperator D * countCut x N

private theorem ordinaryCountCompression_selfAdjoint (D : ℝ) (N : ℕ) :
    IsSelfAdjoint (h.ordinaryCountCompression D N) := by
  change star (countCut x N * h.ordinaryBandOperator D * countCut x N) = _
  simp only [star_mul, (x.F.number.symm _ measurableSet_Iic).star_eq,
    (h.ordinaryBandOperator_selfAdjoint D).star_eq, mul_assoc, ordinaryCountCompression, countCut]

theorem fullBandCompression_selfAdjoint (D : ℝ) (N : ℕ) :
    IsSelfAdjoint (h.fullBandCompression D N) :=
  (h.baseOneStepLift.compression_selfAdjoint D N).add (h.ordinaryCountCompression_selfAdjoint D N)

private theorem countCut_norm (N : ℕ) : ‖countCut x N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic v

private theorem ordinaryCountCompression_norm_le (D : ℝ) (N : ℕ) :
    ‖h.ordinaryCountCompression D N‖ ≤ ‖h.ordinaryBandOperator D‖ := by
  unfold ordinaryCountCompression
  calc
    _ ≤ ‖countCut x N * h.ordinaryBandOperator D‖ * ‖countCut x N‖ := norm_mul_le _ _
    _ ≤ (‖countCut x N‖ * ‖h.ordinaryBandOperator D‖) * ‖countCut x N‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖h.ordinaryBandOperator D‖) * 1 := by gcongr <;> exact countCut_norm _
    _ = _ := by rw [one_mul, mul_one]

private theorem ordinaryCountCompression_tendsto (D : ℝ) (v : x.H.E) :
    Tendsto (fun N => h.ordinaryCountCompression D N v) atTop (𝓝 (h.ordinaryBandOperator D v)) := by
  have hc (w : x.H.E) : Tendsto (fun N => countCut x N w) atTop (𝓝 w) :=
    spectrum_Iic_tendsto x.F.number w
  have hB := ((h.ordinaryBandOperator D).continuous.tendsto v).comp (hc v)
  exact tendsto_apply_of_uniform_bound (fun N => countCut_norm (x := x) N) hB
    (hc (h.ordinaryBandOperator D v))

private theorem ordinaryBandOperator_cut (D : ℝ) :
    h.ordinaryBandOperator D * x.F.energy.P (Iic D) = h.ordinaryBandOperator D := by
  let P := x.F.energy.P (Iic D)
  let B := h.ordinaryBandOperator D
  apply DFunLike.coe_injective
  change (fun w : x.H.E => B (P w)) = fun w => B w
  apply Continuous.ext_on (dense_collisionCore x) (B.continuous.comp P.continuous) B.continuous
  intro u hu
  let v : collisionCoreSubmodule x := ⟨u, hu⟩
  change B (x.F.energy.P (Iic D) v) = B v
  rw [← energyCutCore_coe D v, h.ordinaryBandOperator_core, h.ordinaryBandOperator_core]
  have hfix : energyCutCore D (energyCutCore D v) = energyCutCore D v :=
    Subtype.ext ((energyCutCore_coe D _).trans (energyCutCore_mem D v))
  rw [hfix]

private theorem cut_ordinaryBandOperator (D : ℝ) :
    x.F.energy.P (Iic D) * h.ordinaryBandOperator D = h.ordinaryBandOperator D := by
  have hdj := congrArg star (h.ordinaryBandOperator_cut D)
  simpa only [star_mul, (x.F.energy.symm _ measurableSet_Iic).star_eq,
    (h.ordinaryBandOperator_selfAdjoint D).star_eq] using hdj

/-- Both sides are the full prescribed core action compressed by the same
energy and occupation projection. -/
theorem fullBandCompression_apply (D : ℝ) (N : ℕ) (v : x.H.E) :
    h.fullBandCompression D N v = collisionCompressionCut x D N (h.fullCoreOperator (compressionInput x D N v)) := by
  let C := collisionCompressionCut x D N
  let Q := countCut x N
  let P := x.F.energy.P (Iic D)
  let B := h.ordinaryBandOperator D
  let u := compressionInput x D N v
  have hPi : P * B = B := h.cut_ordinaryBandOperator D
  have hiP : B * P = B := h.ordinaryBandOperator_cut D
  have hQ : Q * P = P * Q := (number_energy_commute x N D).eq
  have he : C * B * C = Q * B * Q := by
    change P * Q * B * (P * Q) = _
    calc
      _ = (Q * P) * B * (P * Q) := congrArg (fun X => X * B * (P * Q)) hQ.symm
      _ = Q * (P * B) * P * Q := by simp only [mul_assoc]
      _ = _ := by rw [hPi, mul_assoc Q B P, hiP]
  have hBu : B u = h.ordinaryCoreOperator u := by
    rw [h.ordinaryBandOperator_core]
    have hfix : energyCutCore D u = u :=
      Subtype.ext ((energyCutCore_coe D _).trans (compressionInput_energy D N v))
    rw [hfix]
  have hbase : h.baseOneStepLift.compression D N v = C (h.baseCoreOperator u) := rfl
  have hordinary : (Q * B * Q) v = C (h.ordinaryCoreOperator u) := by
    rw [← he]
    change C (B u) = _
    rw [hBu]
  change h.baseOneStepLift.compression D N v + (Q * B * Q) v = _
  rw [hbase, hordinary, ← map_add, h.fullCoreOperator_eq_add]

/-- These actual finite-count exponentials tend strongly to the full
energy-band evolution for every signed time and every Hilbert vector. -/
theorem fullBandCompression_exp_tendsto (D t : ℝ) (v : x.H.E) :
    Tendsto (fun N => exp (t • (Complex.I • h.fullBandCompression D N)) v) atTop
      (𝓝 ((h.fullSignedFamily h.baseEnergyFamily (mem_energyBelow (x := x))).cutoffGroup D t v)) := by
  let T := h.baseOneStepLift
  let B := h.ordinaryBandOperator D
  let BN := h.ordinaryCountCompression D
  let GN (N : ℕ) := BoundedInteraction.Group.exponentialGroup
    (T.compression D N) (T.compression_selfAdjoint D N)
  let G := h.baseEnergyFamily.bandGroup D
  have hGN (s : ℝ) (w : x.H.E) : Tendsto (fun N => (GN N).U s w) atTop (𝓝 (G.U s w)) :=
    (T.countAction D).unitaryGroup_tendsto s w
  have hlim := BoundedInteraction.Group.orbit_tendsto GN G BN B
    (C := ‖B‖₊) (h.ordinaryCountCompression_norm_le D) hGN (h.ordinaryCountCompression_tendsto D) t v
  have he (N : ℕ) : (GN N).orbit (BN N) t v =
      exp (t • (Complex.I • h.fullBandCompression D N)) v :=
    BoundedInteraction.Group.orbit_exponentialGroup (T.compression D N) (BN N)
      (T.compression_selfAdjoint D N) (h.ordinaryCountCompression_selfAdjoint D N) t v
  exact hlim.congr he


/-- On a vector in the given energy band the same cutoffs converge to
the global full collision evolution. -/
theorem fullBandCompression_exp_tendsto_on_energy {D : ℝ} (t : ℝ) {v : x.H.E}
    (hv : boundedEnergy x D v) :
    Tendsto (fun N => exp (t • (Complex.I • h.fullBandCompression D N)) v) atTop
      (𝓝 (collision h.fullSignedRealization t v)) := by
  rw [h.fullSignedRealization_evolution]
  change Tendsto _ _ (𝓝 ((h.fullSignedFamily h.baseEnergyFamily (mem_energyBelow (x := x))).unitaryGroup t v))
  rw [(h.fullSignedFamily h.baseEnergyFamily (mem_energyBelow (x := x))).unitaryGroup_apply_eq
    le_rfl ((mem_energyBelow (x := x) D v).mpr hv)]
  exact h.fullBandCompression_exp_tendsto D t v

end FullCollisionCoreBounds
end QG.Scalar.Scattering
