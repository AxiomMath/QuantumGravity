import QG.Scalar.Scattering.LateTime.Waves.LateColourSum
import QG.Scalar.Scattering.DatedPackets.DatedFlightCut
import QG.Scalar.Scattering.Clustering.FastConversionPhysical

/-! The inner colour polynomial on a low-energy cut input of mixed
occupation. The first error is measured before the five inner factors,
the second at the common floor for the outer rotation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical

open private lowerClock_free_boundedEnergy lowerClock_free_finiteCount
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
    {f : Factors x} {w : Field x} {z : Residues p f w} {A : CollisionData}
    {Z Q : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

/-- Apply the physical unitaries to both errors. Only the Taylor sum
and its input require an energy or occupation restriction. -/
theorem DatedRotation.late_cut (h : DatedRotation x S Z Γ)
    (hF : x.F = S.fock c.hbar) (M : Ends z) (R : RadialProduct.Data p A f)
    (ha : Assigned x f) (hreg : f.regular = Z.trans Q)
    (m k : ℕ) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (m+k) v → U v = v) :
    ∀ᶠ L : ℝ in atTop, ∀ v ∈ orderedLow S m, boundedEnergy x (c.hbar * (1/L)) v →
      ∀ {n : ℕ} (j : Fin n → MarkKind) (t : ℝ) (u : Sector n),
        ‖datedEnergyColumn M (some j) t u -
          datedLower R.low t (x.F.free (-t) (datedColourSum c Γ k v))‖ ≤
            ‖x.J.symm (M.C n j t u) - v‖ +
            ((m : ℝ)+1)*((k : ℝ)+2)*((L ^ (-1/2 : ℝ))^(k+1)*‖v‖) := by
  let D := min E (c.mass * R.M.B/2)
  have hB := R.low.shifts.small.1
  have hD : 0 < D := lt_min hE (half_pos hB)
  have hDB : D < c.mass * R.M.B := (min_le_right _ _).trans_lt (half_lt_self hB)
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  have hsmall : Tendsto (fun L : ℝ => c.hbar * L ^ (-1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div,mul_zero] using (tendsto_rpow_neg_atTop hhalf).const_mul c.hbar
  have hbase : Tendsto (fun L : ℝ => c.hbar * (1/L)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c.hbar
  filter_upwards [h.late_sum hF m k hhalf,hsmall.eventually (ge_mem_nhds hD),
    hbase.eventually (ge_mem_nhds hD)] with L hsum htop hlo v hv he n j t u
  obtain ⟨hc,henergy,_,hd⟩ := hsum v hv he
  rw [show (-1+1/2 : ℝ) = -1/2 by norm_num] at henergy hd
  let b := x.F.free (-t) (datedColourSum c Γ k v)
  have hb : finiteCount x (m+k) b :=
    lowerClock_free_finiteCount _ ((field_count_iff S hF).mp hc)
  have hcut := datedFlight_cut M R ha Z Q hreg hDB
    (fun U hU y hy => hfix U hU y (boundedEnergy_mono (min_le_left _ _) hy)) j t u v b
    (boundedEnergy_mono hlo he)
    (finiteCount_mono (Nat.le_add_right _ _) ((field_count_iff S hF).mp hv))
    (lowerClock_free_boundedEnergy _ (boundedEnergy_mono htop henergy)) hb
  refine hcut.trans (add_le_add le_rfl ?_)
  dsimp only [b]
  rw [← map_sub, free_norm]
  exact hd

end QG.Scalar.Scattering
