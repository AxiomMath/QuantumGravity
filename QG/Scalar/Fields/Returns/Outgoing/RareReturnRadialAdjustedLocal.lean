import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialAdjustedSupport

/-! Localization of the actual installed adjusted row to smaller lab thresholds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical LogMass
open Canonical.LowerClock (cut)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B B' : ℝ}

private theorem rareReturn_cut_eq_lowerThreshold (N : ℕ) {H : ℝ} {u : x.H.E}
    (hu : boundedEnergy x H u) (hB : H < B) (hB' : H < B') :
    cut x B N u = cut x B' N u := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [LowerClock.cut_wave x B N n u, LowerClock.cut_wave x B' N n u,
    (boundedEnergy_iff H u).mp hu n] with k hk hk' hzero
  rw [hk, hk']
  by_cases he : (freeTotal c.hbar k).1 ≤ H
  · simp only [LowerClock.energySlice, Set.mem_ofPred_eq, he.trans_lt hB, he.trans_lt hB', true_and]
  · rw [hzero (lt_of_not_ge he), ite_self, ite_self]

/-- The exact adjusted column on a lab sublevel is independent of the
global lower threshold once that threshold exceeds the outgoing sublevel. -/
theorem rareReturn_adjusted_eq_lowerThreshold (G : LowerClockGatedOperator p A ϑ d B)
    (G' : LowerClockGatedOperator p A ϑ d B') {h : ℝ} (hh : 0 ≤ h)
    (hB : Real.exp 1 * h < B) (hB' : Real.exp 1 * h < B')
    (u : collisionCoreSubmodule x) (hu : boundedEnergy x h u) :
    G.op u = G'.op u := by
  let H := Real.exp 1 * h
  let P := x.F.energy.P (Iic H)
  have hG : P (G.op u) = G.op u := rareReturn_adjusted_boundedEnergy G hu
  have hG' : P (G'.op u) = G'.op u := rareReturn_adjusted_boundedEnergy G' hu
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  apply hd.eq_of_inner_right ℂ
  intro v
  rw [← hG, ← hG', ← P.adjoint_inner_left, ← P.adjoint_inner_left,
    show P.adjoint = P from (x.F.energy.symm _ measurableSet_Iic).adjoint_eq]
  let N := max u.property.choose v.property.choose
  have huc : finiteCount x N u := finiteCount_mono (le_max_left _ _) u.property.choose_spec.choose_spec.2
  have hvc : finiteCount x N v := finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
  have hvE : boundedEnergy x H (P v) := by
    change (P * P) v = P v
    change (x.F.energy.P (Iic H) * x.F.energy.P (Iic H)) v = P v
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hvC : finiteCount x N (P v) := by
    dsimp only [P]
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact charge_cut_count (measurable_fst measurableSet_Iic) hvc
  let v' : collisionCoreSubmodule x := ⟨P v, N, H, hvE, hvC⟩
  change ⟪(v' : x.H.E), G.op u⟫_ℂ = ⟪(v' : x.H.E), G'.op u⟫_ℂ
  have hle : h ≤ H := le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr zero_le_one)
  have hcu := rareReturn_cut_eq_lowerThreshold N hu (hle.trans_lt hB) (hle.trans_lt hB')
  have hcv := rareReturn_cut_eq_lowerThreshold N hvE hB hB'
  have h₁ := G.entry N u v' huc hvC
  have h₂ := G'.entry N u v' huc hvC
  change cut x B N (v' : x.H.E) = cut x B' N (v' : x.H.E) at hcv
  rw [hcu, hcv] at h₁
  exact h₁.unique h₂

/-- The exact adjusted energy cutoff extends from the collision core to
all completed Fock vectors, through the strong finite-count cutoffs. -/
theorem rareReturn_adjusted_boundedEnergy_all (G : LowerClockGatedOperator p A ϑ d B)
    {h : ℝ} {u : x.H.E} (hu : boundedEnergy x h u) :
    boundedEnergy x (Real.exp 1 * h) (G.op u) := by
  let P := x.F.energy.P (Iic h)
  let Q := x.F.energy.P (Iic (Real.exp 1*h))
  let v (N : ℕ) := P (x.F.number.P (Iic (N : ℝ)) u)
  have hv : Tendsto v atTop (𝓝 u) := by
    exact (show P u = u from hu) ▸ ((P.continuous.tendsto u).comp (spectrum_Iic_tendsto x.F.number u))
  have hE (N : ℕ) : boundedEnergy x h (v N) := by
    change (P * P) (x.F.number.P (Iic (N : ℝ)) u) = v N
    change (x.F.energy.P (Iic h) * x.F.energy.P (Iic h)) _ = v N
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hcut (N : ℕ) : Q (G.op (v N)) = G.op (v N) := by
    let z : collisionCoreSubmodule x := ⟨v N, collisionCore_project_mem x N h u⟩
    exact rareReturn_adjusted_boundedEnergy G (u := z) (hE N)
  have h₁ := ((Q.continuous.comp G.op.continuous).tendsto u).comp hv
  have h₂ := (G.op.continuous.tendsto u).comp hv
  exact tendsto_nhds_unique (h₁.congr (fun N => hcut N)) h₂

end QG.Scalar.Fields
