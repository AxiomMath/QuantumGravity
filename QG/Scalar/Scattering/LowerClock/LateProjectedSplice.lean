import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGateIdentity
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

/-! Identification of the number-projected splice on a retained soft band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical LogMass Fields
open Canonical.LowerClock (cut gate gateCore low low_finiteCount totalRadial totalAction)

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClock_graph_high_output lowerClock_high_finiteCount
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private rareReturn_generator_boundedEnergy rareReturn_radialTotal_boundedEnergy
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

private theorem lateProjected_total_zero {c : Constants} {x : Realized c}
    {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {w : ℕ → Option ℝ}
    (g : GeneratorLaw p A true) (T : Carrier x ϑ w) (B : ℝ)
    (u : collisionCoreSubmodule x) (hu : finiteCount x 1 u) :
    totalAction g T B u = 0 := by
  let D := totalRadial T B
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g D (fun _ h => LowerClock.totalRadial_core T B h)
  have hD : finiteCount x 1 (D u) :=
    low_finiteCount B (UpperClock.carrier_finiteCount T 1 (low_finiteCount B hu))
  have h₁ : K₁ u = 0 :=
    QG.Spectral.graphUnique (collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u)
      (g.2.2.2 _ hu)
  have h₂ : K₂ u = 0 :=
    QG.Spectral.graphUnique (collisionColumn_graph g D (fun _ h => LowerClock.totalRadial_core T B h) u)
      (g.2.2.2 _ hD)
  change (-(1 / 4 : ℂ)) • (D (K₁ u) + K₂ u) = 0
  simp only [h₁, h₂, map_zero, add_zero, smul_zero]

private theorem lateProjected_total_support {c : Constants} {x : Realized c}
    {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {w : ℕ → Option ℝ}
    (g : GeneratorLaw p A true) (T : Carrier x ϑ w) (B : ℝ)
    (u : collisionCoreSubmodule x) {h : ℝ} (hu : boundedEnergy x h u) :
    boundedEnergy x (Real.exp 1 * h) (totalAction g T B u) ∧
      ∀ n < 2, x.F.wave n (totalAction g T B u) =ᵐ[volume] 0 := by
  let D := totalRadial T B
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g D (fun _ h => LowerClock.totalRadial_core T B h)
  have h₁ : Graph x.K.operator u (K₁ u) :=
    collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u
  have h₂ : Graph x.K.operator (D u) (K₂ u) :=
    collisionColumn_graph g D (fun _ h => LowerClock.totalRadial_core T B h) u
  let Z := -(1 / 4 : ℂ) • (D (K₁ u) + K₂ u)
  refine ⟨?_, ?_⟩
  · have hrad {v : x.H.E} (hv : boundedEnergy x h v) :
        boundedEnergy x (Real.exp 1 * h) (D v) :=
      rareReturn_radialTotal_boundedEnergy T (occupationRadialCarrier_restScreen x ϑ w) B hv
    have hE₁ := hrad (rareReturn_generator_boundedEnergy g hu h₁)
    have hE₂ := rareReturn_generator_boundedEnergy g (hrad hu) h₂
    change x.F.energy.P (Iic (Real.exp 1 * h)) Z = Z
    unfold boundedEnergy at hE₁ hE₂
    dsimp only [Z]
    rw [map_smul, map_add, hE₁, hE₂]
  · intro n hn
    have hlow₁ : x.F.wave n (D (K₁ u)) =ᵐ[volume] 0 := by
      have ha := energy_wave x (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) n
        (T.op (low x B (K₁ u)))
      filter_upwards [ha, T.wave_small hn (low x B (K₁ u))] with k hk hz
      change x.F.wave n (x.F.energy.P (Ioo 0 B) (T.op (low x B (K₁ u)))) k = _
      rw [hk, hz, Pi.zero_apply, ite_self]
    have hlow₂ : x.F.wave n (K₂ u) =ᵐ[volume] 0 := by
      rw [← lowerClock_graph_high_output g h₂]
      exact fockHighCountProjection_wave_low x.F hn _
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    change x.F.wave n Z =ᵐ[volume] 0
    filter_upwards [S.wave_smul n (-(1 / 4 : ℂ)) (D (K₁ u) + K₂ u),
      S.wave_add n (D (K₁ u)) (K₂ u), hlow₁, hlow₂] with k hk ha hL hK
    simp only [Z, S] at hk ha ⊢
    rw [hk, Pi.smul_apply, ha, Pi.add_apply, hL, hK, Pi.zero_apply, add_zero, smul_zero]

/-- Below the gate ceiling of the retained count, its exact number
projection cancels the total columns and retains the gated comparison. -/
theorem late_projected_splice {c : Constants} {x : Realized c}
    {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : ActiveBands.Data}
    {B : ℝ} {w : ℕ → Option ℝ}
    (g : GeneratorLaw p A true) (T : Carrier x ϑ w)
    (G : LowerClockGatedOperator p A ϑ d B) {h : ℝ} {N : ℕ}
    (hh : 0 < h) (hB : Real.exp 1 * h < B) (hcap : Real.exp 1 * h ≤ c.mass * Real.exp (-((N : ℝ)^2)))
    (u : collisionCoreSubmodule x) (hu : boundedEnergy x h u) (hN : finiteCount x N u) :
    let P := LowerClock.cut x B N
    x.F.number.P (Iic (N : ℝ)) (lowerClock_spliceAction g T G u) = P (G.op (P u)) := by
  intro P
  let Q := x.F.number.P (Iic (N : ℝ))
  let H := fockHighCountProjection x.F (u : x.H.E)
  let Z := totalAction g T B u
  have henlarge : h ≤ Real.exp 1 * h :=
    le_mul_of_one_le_left hh.le (Real.one_le_exp_iff.mpr zero_le_one)
  have hHE : boundedEnergy x h H := by
    refine (boundedEnergy_iff h H).mpr fun n => ?_
    by_cases hn : 2 ≤ n
    · filter_upwards [fockHighCountProjection_wave_high x.F hn (u : x.H.E),
        (boundedEnergy_iff h (u : x.H.E)).mp hu n] with k hk hu hgt
      rw [hk, hu hgt]
    · filter_upwards [fockHighCountProjection_wave_low x.F (by omega : n < 2) (u : x.H.E)]
        with k hk _
      exact hk
  have hgateH : gate x B H = H :=
    (rareReturn_lowerGate_eq_of_fixedCount (henlarge.trans_lt hB) (henlarge.trans hcap)
      hHE (lowerClock_high_finiteCount N hN) (fun n hn => fockHighCountProjection_wave_low x.F hn _)).2
  have hgateU : gate x B (u : x.H.E) = H := by
    rw [← hgateH]
    apply wave_extensionality x.F
    intro n
    by_cases hn : 2 ≤ n
    · filter_upwards [LowerClock.gate_wave x B n (u : x.H.E), LowerClock.gate_wave x B n H,
        fockHighCountProjection_wave_high x.F hn (u : x.H.E)] with k hk hg hh
      rw [hk, hg, hh]
    · filter_upwards [LowerClock.gate_wave x B n (u : x.H.E), LowerClock.gate_wave x B n H]
        with k hk hg
      simp only [hk, hg, hn, false_and, ite_false]
  have hsame : totalAction g T B (gateCore B u) = Z := by
    have hzero : totalAction g T B (u - gateCore B u) = 0 := by
      apply lateProjected_total_zero
      change finiteCount x 1 ((u : x.H.E) - gate x B u)
      rw [hgateU]
      exact UpperClock.lowCount_complement _
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  have hQcomm (v : x.H.E) : gate x B (Q v) = Q (gate x B v) := by
    apply wave_extensionality x.F
    intro n
    filter_upwards [LowerClock.gate_wave x B n (Q v), LowerClock.gate_wave x B n v,
      x.F.count (Iic (N : ℝ)) measurableSet_Iic n (gate x B v),
      x.F.count (Iic (N : ℝ)) measurableSet_Iic n v] with k hgQ hg hQg hQ
    rw [hgQ, hQg, hg, hQ]
    split_ifs <;> rfl
  obtain ⟨hZE, hZlow⟩ := lateProjected_total_support g T B u hu
  have hZQ : boundedEnergy x (Real.exp 1 * h) (Q Z) := by
    refine (boundedEnergy_iff _ _).mpr fun n => ?_
    filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n Z,
      (boundedEnergy_iff _ _).mp hZE n] with k hk hz hgt
    rw [hk, hz hgt, ite_self]
  have hQcount : finiteCount x N (Q Z) := by
    unfold finiteCount
    have hQQ : Q * Q = Q := by
      change x.F.number.P (Iic (N : ℝ)) * x.F.number.P (Iic (N : ℝ)) = _
      rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    exact DFunLike.congr_fun hQQ Z
  have hgateZ : gate x B (Q Z) = Q Z := by
    apply (rareReturn_lowerGate_eq_of_fixedCount hB hcap hZQ hQcount ?_).2
    intro n hn
    filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n Z, hZlow n hn] with k hk hz
    rw [hk, hz, Pi.zero_apply, ite_self]
  have hG : gate x B (G.op (gate x B u)) = G.op u := DFunLike.congr_fun G.compressed (u : x.H.E)
  have hcut : P u = gate x B u := LowerClock.cut_eq_gate_of_finiteCount x B hN
  change Q (Z + (G.op u - gate x B (totalAction g T B (gateCore B u)))) = P (G.op (P u))
  rw [hsame, map_add, map_sub, ← hQcomm, hgateZ, hcut]
  change Q Z + (Q (G.op u) - Q Z) = cut x B N (G.op (gate x B u))
  rw [LowerClock.cut_apply_eq_gate, hQcomm, hG]
  abel

end QG.Scalar.Scattering
