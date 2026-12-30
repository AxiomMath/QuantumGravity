import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalWeight

/-! Signed homogeneous propagation for the exact installed lower splice. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Recognition Canonical LogMass RadialGroup
open Canonical.LowerClock (low gate totalAction)

open private rareReturn_weightCore from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalWeight
open private rareReturn_bandSymbol rareReturn_bandSymbol_bb from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private gate_apply_energy from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private rareReturn_insert_displacement_in_low from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B q : ℝ} {w : ℕ → Option ℝ} {full : Bool}

private theorem rareReturn_weight_right_cut (hq : 0 ≤ q) (v : x.H.E) :
    rareReturn_lowerWeight x B q (x.F.energy.P (Iic B) v) = rareReturn_lowerWeight x B q v := by
  have he : rareReturn_bandSymbol B q * ind (Iic B) = rareReturn_bandSymbol B q := by
    funext e
    by_cases he : e ∈ Icc 0 B
    · simp [rareReturn_bandSymbol, ind, he, show e ∈ Iic B from he.2]
    · simp [rareReturn_bandSymbol, he]
  rw [rareReturn_lowerWeight, ← boundedInd x.F.energy measurableSet_Iic,
    boundedMul x.F.energy (rareReturn_bandSymbol_bb B hq) (indBB measurableSet_Iic), he]

private theorem rareReturn_weight_gate (hq : 0 ≤ q) (v : x.H.E) :
    rareReturn_lowerWeight x B q (gate x B v) = gate x B (rareReturn_lowerWeight x B q v) := by
  have hc := bounded_commutes_of_events x.F.energy (gate x B)
    (fun S hS => by
      apply ContinuousLinearMap.ext
      exact gate_apply_energy x B S hS) (rareReturn_bandSymbol_bb B hq)
  exact DFunLike.congr_fun hc.eq.symm v

private theorem rareReturn_adjusted_weight_commutator (G : LowerClockGatedOperator p A ϑ d B)
    (hq : 0 < q) (v : x.H.E) :
    ‖rareReturn_lowerWeight x B q (G.op v) - G.op (rareReturn_lowerWeight x B q v)‖ ≤
      (((Real.exp 1)^q + 1) * ‖G.op‖) * ‖rareReturn_lowerWeight x B q v‖ := by
  let P := x.F.energy.P (Iic B)
  let W := rareReturn_lowerWeight x B q
  have hp : boundedEnergy x B (P v) :=
    DFunLike.congr_fun ((x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic).symm.trans
      (by rw [inter_self])) v
  have hG (z : x.H.E) : gate x B (G.op (gate x B z)) = G.op z := DFunLike.congr_fun G.compressed z
  have he : G.op (P v) = G.op v := by
    rw [← hG (P v), ← hG v, gate_apply_energy x B _ measurableSet_Iic]
    have hg := LowerClock.gate_boundedEnergy x B v
    change P (gate x B v) = gate x B v at hg
    rw [hg]
  obtain ⟨z, hz, hn⟩ := rareReturn_adjusted_preserves_homogeneous G hq
    (rareReturn_lowerWeight_graph hq.le hp)
  rw [he] at hz
  have hleft : ‖W (G.op v)‖ ≤ (Real.exp 1)^q * ‖G.op‖ * ‖W v‖ :=
    (rareReturn_lowerWeight_le_graph hq.le hz).trans (by
      simpa only [W, P, rareReturn_weight_right_cut hq.le] using hn)
  calc
    _ ≤ ‖W (G.op v)‖ + ‖G.op (W v)‖ := norm_sub_le _ _
    _ ≤ (Real.exp 1)^q * ‖G.op‖ * ‖W v‖ + ‖G.op‖ * ‖W v‖ :=
      add_le_add hleft (G.op.le_opNorm _)
    _ = _ := by ring

/-- Both signed orbits of the exact splice have bounded-time homogeneous
propagation on the installed Fock energy band. The only collision norm
input here is linear occupation growth on that fixed band. -/
theorem rareReturn_lowerClock_splice_weight_propagation
    (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full)
    (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (F : Flow x) (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {D M : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hq : 0 < q) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x B u → finiteCount x n u →
      Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ C ≥ (0 : ℝ), ∀ t v, ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤
      Real.exp (C * |t|) * ‖rareReturn_lowerWeight x B q v‖ := by
  obtain ⟨C, hC, htotal⟩ := rareReturn_total_weight_commutator g T hscreen hD hcut hq.le hM hprice
  let C₁ := ((Real.exp 1)^q + 1) * ‖G.op‖
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let W := rareReturn_lowerWeight x B q
  let Wc := rareReturn_weightCore (B := B) (x := x) hq.le
  let X := lowerClock_spliceAction g T G
  let T₀ := totalAction g T B
  let P := gate x B
  let Pc := lowerClock_gateLinear (x := x) B
  have hw (u : collisionCoreSubmodule x) : (Wc u : x.H.E) = W u := rfl
  have hp (u : collisionCoreSubmodule x) : Wc (Pc u) = Pc (Wc u) :=
    Subtype.ext (rareReturn_weight_gate (B := B) hq.le (u : x.H.E))
  have hin (u : collisionCoreSubmodule x) :
      ‖W (lowerClock_insideTotal g T B u) - lowerClock_insideTotal g T B (Wc u)‖ ≤ C * ‖W u‖ := by
    change ‖W (P (T₀ (Pc u))) - P (T₀ (Pc (Wc u)))‖ ≤ _
    rw [rareReturn_weight_gate hq.le, ← hp, ← map_sub]
    refine (lowerClock_gate_contract B _).trans ((htotal (Pc u)).trans ?_)
    change C * ‖W (P u)‖ ≤ C * ‖W u‖
    rw [rareReturn_weight_gate hq.le]
    exact mul_le_mul_of_nonneg_left (lowerClock_gate_contract B _) hC
  refine ⟨2*C + C₁, by positivity, ?_⟩
  intro t v
  apply rareReturn_flow_propagate_of_core_bound F W Wc X hw
    (rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF)
    (by positivity) _ t v
  intro u
  let Y := lowerClock_insideTotal g T B
  have he : W (X u) - X (Wc u) = (W (T₀ u) - T₀ (Wc u)) +
      ((W (G.op u) - G.op (W u)) - (W (Y u) - Y (Wc u))) := by
    change W (T₀ u + (G.op u - Y u)) - (T₀ (Wc u) + (G.op (W u) - Y (Wc u))) = _
    rw [map_add, map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖W (T₀ u) - T₀ (Wc u)‖ + (‖W (G.op u) - G.op (W u)‖ + ‖W (Y u) - Y (Wc u)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ C * ‖W u‖ + (C₁ * ‖W u‖ + C * ‖W u‖) :=
      add_le_add (htotal u) (add_le_add (rareReturn_adjusted_weight_commutator G hq u) (hin u))
    _ = _ := by ring

/-- An arbitrary maximal homogeneous graph column can pass through the
splice once the bounded representative propagates on the installed band. -/
theorem rareReturn_lowerClock_splice_preserves_homogeneous
    (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hW : ∀ t, |t| ≤ 1 → ∀ v, ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤
      K * ‖rareReturn_lowerWeight x B q v‖)
    {t : ℝ} (ht : |t| ≤ 1) {u w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w) :
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (F.run t u) z ∧
      ‖z‖ ≤ (K+2) * ‖w‖ := by
  let W := rareReturn_lowerWeight x B q
  let v := F.run t u - u
  have hl := rareReturn_insert_displacement_in_low G hA hS hrows g T F hF t u
  have hv : boundedEnergy x B v := by
    change low x B v = v at hl
    rw [← hl]
    exact LowerClock.low_boundedEnergy B v
  have hz := rareReturn_lowerWeight_graph hq hv
  have he : v + u = F.run t u := sub_add_cancel _ _
  obtain ⟨hvdom, hvval⟩ := hz
  obtain ⟨hudom, huval⟩ := hw
  have hsum : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (v + u) (W v + w) :=
    ⟨Submodule.add_mem _ hvdom hudom, ((x.F.energy.mult (radialFockEnergySymbol 0 q)).map_add
      ⟨v, hvdom⟩ ⟨u, hudom⟩).trans (congrArg₂ (· + ·) hvval huval)⟩
  rw [he] at hsum
  refine ⟨_, hsum, ?_⟩
  change ‖W (F.run t u - u) + w‖ ≤ _
  rw [map_sub]
  have hwu := rareReturn_lowerWeight_le_graph (B := B) hq (show Graph _ u w from ⟨hudom, huval⟩)
  calc
    _ ≤ ‖W (F.run t u)‖ + ‖W u‖ + ‖w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ K * ‖w‖ + ‖w‖ + ‖w‖ :=
      add_le_add (add_le_add ((hW t ht u).trans (mul_le_mul_of_nonneg_left hwu hK)) hwu) le_rfl
    _ = _ := by ring

end QG.Scalar.Fields
