import QG.Scalar.Scattering.Reserves.ReserveLargePatch
import QG.Scalar.Scattering.Radial.OccupationLogMassInverse

/-! Positivity of the physical rest-shape measure on an open unit patch. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve

private theorem reserve_restShape_continuousAt {n : ℕ} {q : Shell n}
    (hq : massShell q) : ContinuousAt (restShape (n := n)) q := by
  have hT : Continuous (total (n := n)) := by unfold total nullVec; fun_prop
  have hM : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have ht := future_total_of_massShell hq
  have hpos : 0 < (total q).1 + invariantMass (total q) :=
    add_pos ((norm_nonneg _).trans_lt ht) hq.2
  apply continuousAt_pi.mpr
  intro i
  have hp : ContinuousAt (fun k : Shell n => (nullVec (k i)).2) q :=
    (continuous_apply i).continuousAt
  have he : ContinuousAt (fun k : Shell n => (nullVec (k i)).1) q :=
    (continuous_apply i).norm.continuousAt
  have hs := hT.snd.neg.continuousAt (x := q)
  have hm := (hM.comp hT).continuousAt (x := q)
  have hE := hT.fst.continuousAt (x := q)
  have hb : ContinuousAt (fun k : Shell n =>
      (boostTo ((total k).1, -(total k).2) (nullVec (k i))).2) q := by
    unfold boostTo
    have hrev (k : Shell n) :
        invariantMass ((total k).1, -(total k).2) = invariantMass (total k) := by
      simp [invariantMass, minkowski]
    simp only [hrev]
    exact hp.add (((he.add ((hs.inner hp).div (hE.add hm) hpos.ne')).div hm hq.2.ne').smul hs)
  unfold restShape rest
  exact hm.inv₀ hq.2.ne' |>.smul hb

private theorem reserve_restShape_unit {n : ℕ} {q : Shell n} (hq : q ∈ unitShapes n) :
    massShell q ∧ restShape q = q := by
  have hi : invariantMass (total q) = 1 := by rw [hq.2]; simp [invariantMass, minkowski]
  refine ⟨⟨hq.1, by rw [hi]; exact zero_lt_one⟩, ?_⟩
  funext i
  unfold restShape rest
  rw [hi, inv_one, one_smul, hq.2]
  simp [boostTo, invariantMass, minkowski, nullVec]

/-- Every relative-open neighborhood of a unit rest shape has positive
measure for the actual occupation rest disintegration. -/
theorem reserve_restMeasure_open_pos (c : Constants) (ϑ : Cutoff) {n : ℕ}
    {U : Set (Shell (2+n))} (hU : IsOpen U)
    (hunit : (unitShapes (2+n) ∩ U).Nonempty) : 0 < occupationRestMeasure n U := by
  obtain ⟨q, hq, hqU⟩ := hunit
  obtain ⟨hm, hr⟩ := reserve_restShape_unit hq
  by_contra! hzero
  have h₀ : occupationRestMeasure n U = 0 := le_antisymm hzero bot_le
  have h₁ : ∀ᵐ p ∂occupationRestMeasure n, p ∉ U := by
    rw [ae_iff]
    simpa using h₀
  have h₂ : ∀ᵐ p ∂((volume : Measure Space3).prod (occupationRestMeasure n)), p.2 ∉ U :=
    Measure.quasiMeasurePreserving_snd.ae h₁
  have h₃ : ∀ᵐ z ∂occupationLogMassProduct n, z.1.2 ∉ U :=
    Measure.quasiMeasurePreserving_fst.ae h₂
  have h := ae_occupationLogMassCoordinates_cartesian c ϑ n h₃
  let f (k : Shell (2+n)) := restShape (c.hbar • k)
  let k₀ := c.hbar⁻¹ • q
  have hk : c.hbar • k₀ = q := smul_inv_smul₀ c.quantum.ne' q
  have hc : ContinuousAt f k₀ := by
    have hh : ContinuousAt restShape (c.hbar • k₀) := by
      rw [hk]
      exact reserve_restShape_continuousAt hm
    exact hh.comp (continuous_const_smul _).continuousAt
  have hkU : f k₀ ∈ U := by
    change restShape (c.hbar • k₀) ∈ U
    rw [hk, hr]
    exact hqU
  have hp : f ⁻¹' U ∈ 𝓝 k₀ := hc (hU.mem_nhds hkU)
  obtain ⟨V, hV, hVO, hkV⟩ := mem_nhds_iff.mp hp
  have hnull : (volume : Measure (Shell (2+n))) (f ⁻¹' U) = 0 := by
    change (volume : Measure (Shell (2+n))) {k | f k ∈ U} = 0
    simpa [ae_iff, f, occupationLogMassCoordinates] using h
  have hvpos := hVO.measure_pos (volume : Measure (Shell (2+n))) ⟨k₀,hkV⟩
  exact hvpos.not_ge ((measure_mono hV).trans_eq hnull)

end QG.Scalar.Scattering
