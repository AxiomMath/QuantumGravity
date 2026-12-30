import QG.Scalar.Scattering.Collision.Generators.FullBandCompression
import QG.Scalar.Scattering.Collision.Angular.FullMixedBandProjection
import QG.Scalar.Scattering.Collision.Generators.OrdinaryPairColumn

/-! Stabilization of the full diagonal and convergence of the mixed pair column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable (h : FullCollisionCoreBounds p A)

/-- The exact mixed diagonal after restricting total lab energy to the band. -/
def mixedBandDiagonal (D : ℝ) : Op x.H :=
  fullMixedBandProjection x D * h.fullBandCompression D 3 * fullMixedBandProjection x D

/-- The full column from the mixed band into its orthogonal complement. -/
def mixedBandCrossing (D : ℝ) : Op x.H :=
  (1 - fullMixedBandProjection x D) *
    (h.baseOneStepLift.compression D 3 + h.ordinaryBandOperator D) * fullMixedBandProjection x D

theorem mixedBandDiagonal_eq (D : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    fullMixedBandProjection x D * h.fullBandCompression D N * fullMixedBandProjection x D =
      h.mixedBandDiagonal D := by
  let P := fullMixedBandProjection x D
  apply ContinuousLinearMap.ext
  intro v
  let u : collisionCoreSubmodule x :=
    ⟨P v, 2, D, fullMixedBandProjection_energy x D v, fullMixedBandProjection_count x D v⟩
  have hc {n : ℕ} (hn : 2 ≤ n) : compressionInput x D n (P v) = u :=
    Subtype.ext (collisionCompressionCut_fixed (fullMixedBandProjection_energy x D v)
      (finiteCount_mono hn (fullMixedBandProjection_count x D v)))
  change P (h.fullBandCompression D N (P v)) = P (h.fullBandCompression D 3 (P v))
  rw [h.fullBandCompression_apply, h.fullBandCompression_apply, hc hN, hc (by decide : 2 ≤ 3)]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
    fullMixedBandProjection_collisionCompressionCut x D hN,
    fullMixedBandProjection_collisionCompressionCut x D (by decide : 2 ≤ 3)]

private theorem baseCompression_mixedBand_eq (D : ℝ) {N : ℕ} (hN : 3 ≤ N) :
    h.baseOneStepLift.compression D N * fullMixedBandProjection x D =
      h.baseOneStepLift.compression D 3 * fullMixedBandProjection x D := by
  apply ContinuousLinearMap.ext
  intro v
  let P := fullMixedBandProjection x D
  let u : collisionCoreSubmodule x :=
    ⟨P v, 2, D, fullMixedBandProjection_energy x D v, fullMixedBandProjection_count x D v⟩
  change h.baseOneStepLift.compression D N u = h.baseOneStepLift.compression D 3 u
  exact (h.baseOneStepLift.compression_eq_core u (fullMixedBandProjection_energy x D v)
    (fullMixedBandProjection_count x D v) hN).trans
    (h.baseOneStepLift.compression_eq_core u (fullMixedBandProjection_energy x D v)
      (fullMixedBandProjection_count x D v) (by decide : 2 + 1 ≤ 3)).symm

private theorem countCut_compl (N : ℕ) :
    1 - x.F.number.P (Iic (N : ℝ)) = x.F.number.P (Ioi (N : ℝ)) := by
  apply (sub_eq_iff_eq_add).2
  apply ContinuousLinearMap.ext
  intro v
  let Q := x.F.number.P (Ioi (N : ℝ))
  let R := x.F.number.P (Iic (N : ℝ))
  let F : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  change v = Q v + R v
  apply wave_extensionality x.F
  intro n
  filter_upwards [F.wave_add n (Q v) (R v), x.F.count (Ioi (N : ℝ)) measurableSet_Ioi n v,
    x.F.count (Iic (N : ℝ)) measurableSet_Iic n v] with k hak hq hr
  change x.F.wave n (Q v + R v) k = _ at hak
  rw [hak]
  change x.F.wave n v k =
    x.F.wave n (x.F.number.P (Ioi (N : ℝ)) v) k + x.F.wave n (x.F.number.P (Iic (N : ℝ)) v) k
  rw [hq, hr]
  by_cases hn : (n : ℝ) ≤ N
  · simp [mem_Ioi, mem_Iic, hn, not_lt.mpr hn]
  · simp [mem_Ioi, mem_Iic, hn, lt_of_not_ge hn]

/-- The complement column of the actual cutoff converges in operator
norm. Only the ordinary higher-degree tail has to tend to zero. -/
theorem mixedBandCrossing_tendsto (hreserve : OrdinaryBandReserve p A)
    {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun N => (1 - fullMixedBandProjection x D) * h.fullBandCompression D N *
      fullMixedBandProjection x D) atTop (𝓝 (h.mixedBandCrossing D)) := by
  let P := fullMixedBandProjection x D
  let B := h.ordinaryBandOperator D
  let C := collisionCompressionCut x D 2
  let Q (N : ℕ) := x.F.number.P (Iic (N : ℝ))
  let T (N : ℕ) := h.baseOneStepLift.compression D N
  let tail (N : ℕ) := x.F.number.P (Ioi (N : ℝ)) * B * C
  have ht : Tendsto tail atTop (𝓝 0) := h.ordinaryPairColumn_tail_tendsto hreserve hD
  have hsmall : Tendsto (fun N => (1 - P) * tail N * P) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (ht.const_mul (1 - P)).mul_const P
  have hlim := (tendsto_const_nhds (x := h.mixedBandCrossing D)).sub hsmall
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  have hQP : Q N * P = P := by
    apply ContinuousLinearMap.ext
    intro v
    exact finiteCount_mono (by omega) (fullMixedBandProjection_count x D v)
  have hCP : C * P = P := collisionCompressionCut_fullMixedBandProjection x D le_rfl
  have hTP : T N * P = T 3 * P := h.baseCompression_mixedBand_eq D hN
  change (1 - P) * (T 3 + B) * P - (1 - P) * tail N * P =
    (1 - P) * (T N + Q N * B * Q N) * P
  have htail : tail N * P = (1 - Q N) * B * P := by
    calc
      _ = x.F.number.P (Ioi (N : ℝ)) * B * (C * P) := by simp only [tail, mul_assoc]
      _ = _ := by rw [hCP, ← countCut_compl N]
  calc
    _ = (1 - P) * (T 3 * P) + (1 - P) * (Q N * B * P) := by
      rw [show (1 - P) * tail N * P = (1 - P) * ((1 - Q N) * B * P) by
        rw [mul_assoc, htail]]
      noncomm_ring
    _ = _ := by
      rw [← hTP]
      simp only [mul_assoc, add_mul, mul_add, hQP]

end FullCollisionCoreBounds

end QG.Scalar.Scattering
