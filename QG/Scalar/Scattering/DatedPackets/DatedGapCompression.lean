import QG.Scalar.Scattering.DatedPackets.DatedColourStep
import QG.Scalar.Scattering.Transport.FieldCutEnergy
import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Scattering.PairComparison.PairCompression
import QG.Spectral.Compact

/-! Bounded representatives of a dated colour generator on joint Fock cuts. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Spectral

/-- After the joint count and energy projection, the dated colour generator
is bounded on the full carrier with the same cost as on the cut. -/
theorem DatedColourStep.compression {c : Constants} {x : Realized c} {S : Sectors x.H}
    {G : Spectrum x.H} (h : DatedColourStep x S G) (hF : x.F = S.fock c.hbar)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ A : Op x.H, ‖A‖ ≤ L ^ (-1+ε) ∧
      ∀ v, v ∈ orderedLow S m → boundedEnergy x (c.hbar * (1/L)) v →
        Graph G.operator v (A v) := by
  filter_upwards [h m ε hε, eventually_gt_atTop (0 : ℝ)] with L hStep hL
  let D := c.hbar * (1/L)
  let P := collisionCompressionCut x D m
  have hLow (v : x.H.E) : P v ∈ orderedLow S m := by
    apply (field_count_iff S hF).mpr
    change finiteCount x m (x.F.energy.P (Iic D) (x.F.number.P (Iic (m : ℝ)) v))
    apply finiteCount_energyCut _ measurableSet_Iic
    rw [finiteCount, ← mul_apply_eq_comp,
      ← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hEnergy (v : x.H.E) : boundedEnergy x D (P v) := compressionInput_energy D m v
  have hColumn (v : x.H.E) := hStep (P v) (hLow v) (hEnergy v)
  have hDomain (v : x.H.E) : P v ∈ G.operator.domain := (hColumn v).1.choose
  let T := G.operator.toFun.comp (P.toLinearMap.codRestrict G.operator.domain hDomain)
  have hGraph (v : x.H.E) : Graph G.operator (P v) (T v) := ⟨hDomain v, rfl⟩
  have hNonneg : 0 ≤ L ^ (-1+ε) := Real.rpow_nonneg hL.le _
  have hBound (v : x.H.E) : ‖T v‖ ≤ L ^ (-1+ε) * ‖v‖ := by
    rw [← datedColourApply_eq (hGraph v)]
    exact (hColumn v).2.2.2.1.trans
      (mul_le_mul_of_nonneg_left (collisionCompressionCut_contract D m v) hNonneg)
  refine ⟨T.mkContinuous _ hBound, T.mkContinuous_norm_le hNonneg hBound, ?_⟩
  intro v hvN hvD
  have hvP : P v = v := collisionCompressionCut_fixed hvD ((field_count_iff S hF).mp hvN)
  change Graph G.operator v (T v)
  simpa only [hvP] using hGraph v

/-- A bounded representative of the colour generator is symmetric on the
common count and energy cut where it agrees with the graph. -/
theorem DatedColourStep.compression_symmetric {c : Constants} {x : Realized c}
    {S : Sectors x.H} {G : Spectrum x.H} {m : ℕ} {L : ℝ} {A : Op x.H}
    (hA : ∀ v, v ∈ orderedLow S m → boundedEnergy x (c.hbar * (1/L)) v →
      Graph G.operator v (A v))
    {u v : x.H.E} (huN : u ∈ orderedLow S m) (huD : boundedEnergy x (c.hbar * (1/L)) u)
    (hvN : v ∈ orderedLow S m) (hvD : boundedEnergy x (c.hbar * (1/L)) v) :
    ⟪u, A v⟫_ℂ = ⟪A u, v⟫_ℂ :=
  (symmetricPair (symmetricOfSelfAdjoint (G.real id measurable_id))
    (hA u huN huD) (hA v hvN hvD)).symm

end QG.Scalar.Scattering
