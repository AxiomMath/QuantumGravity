import QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator

/-! The exact skew lower splice on the finite-count bounded-energy collision core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass Recognition
open Canonical.LowerClock (gate cut gateCore gate_finiteCount gate_isSelfAdjoint gate_mul_self
  cut_eq_gate_of_finiteCount totalAction totalRadial totalRadial_skew)

variable {c : Constants} {x : Realized c}
variable {p : Packets x} {A : CollisionData} {full : Bool} {ϑ : Cutoff} {w : ℕ → Option ℝ}
variable {d : ActiveBands.Data} {B : ℝ}

private theorem lowerClock_dense_core :
    DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
  (dense_collisionCore x).denseRange_val

private theorem lowerClock_gate_idem (u : x.H.E) : gate x B (gate x B u) = gate x B u :=
  DFunLike.congr_fun (gate_mul_self x B) u

theorem LowerClockGatedOperator.compressed (G : LowerClockGatedOperator p A ϑ d B) :
    gate x B * G.op * gate x B = G.op := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dense_collisionCore x) (gate x B * G.op * gate x B).continuous G.op.continuous
  intro u hu
  apply (lowerClock_dense_core (x := x)).eq_of_inner_right ℂ
  intro v
  let u' : collisionCoreSubmodule x := ⟨u, hu⟩
  let N := max u'.property.choose v.property.choose
  have huN : finiteCount x N u' := finiteCount_mono (le_max_left _ _) u'.property.choose_spec.choose_spec.2
  have hvN : finiteCount x N v := finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
  have huG : finiteCount x N (gateCore B u') := gate_finiteCount x B huN
  have hvG : finiteCount x N (gateCore B v) := gate_finiteCount x B hvN
  have hall := G.entry N u' v huN hvN
  have hin := G.entry N (gateCore B u') (gateCore B v) huG hvG
  rw [cut_eq_gate_of_finiteCount x B huN, cut_eq_gate_of_finiteCount x B hvN] at hall
  rw [cut_eq_gate_of_finiteCount x B huG, cut_eq_gate_of_finiteCount x B hvG] at hin
  change HasSum (fun j => LowerClock.band p A ϑ d j N (gate x B (gate x B u')) (gate x B (gate x B v)))
    ⟪(gateCore B v : x.H.E), G.op (gateCore B u')⟫_ℂ at hin
  rw [lowerClock_gate_idem, lowerClock_gate_idem] at hin
  change ⟪(v : x.H.E), gate x B (G.op (gate x B u'))⟫_ℂ = ⟪(v : x.H.E), G.op u'⟫_ℂ
  rw [← (gate x B).adjoint_inner_left, (gate_isSelfAdjoint x B).adjoint_eq]
  exact hin.unique hall

def lowerClock_gateLinear (B : ℝ) : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x where
  toFun := gateCore B
  map_add' u v := Subtype.ext (map_add (gate x B) (u : x.H.E) (v : x.H.E))
  map_smul' a u := Subtype.ext (map_smul (gate x B) a (u : x.H.E))

def lowerClock_insideTotal (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  (gate x B).toLinearMap.comp ((totalAction g T B).comp (lowerClock_gateLinear B))

/-- Total lower anticommutator plus the bounded angular insertion minus
the same total anticommutator compressed to the lower count gate. -/
def lowerClock_spliceAction (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (G : LowerClockGatedOperator p A ϑ d B) : collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  totalAction g T B + (G.op.toLinearMap.comp (collisionCoreSubmodule x).subtype - lowerClock_insideTotal g T B)

theorem lowerClock_splice_iff_action (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (N : ℕ) (u v : collisionCoreSubmodule x) (hu : finiteCount x N u) (hv : finiteCount x N v)
    (z : ℂ) : LowerClock.splice p A ϑ d B T.op N u v z ↔
      z = ⟪(v : x.H.E), lowerClock_spliceAction g T G u⟫_ℂ :=
  LowerClock.splice_iff_operator_entry g T d hA hS hrows G.energy G.op N u v hu hv
    (G.entry N u v hu hv) z

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

theorem lowerClock_totalAction_skew (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), totalAction g T B u⟫_ℂ = -conj ⟪(u : x.H.E), totalAction g T B v⟫_ℂ := by
  let D := totalRadial T B
  let K := collisionColumn g (1 : Op x.H) (fun _ h => h)
  have hD : D.adjoint = -D := totalRadial_skew T B hT
  have hinner (a b : x.H.E) : conj ⟪a,D b⟫_ℂ = -⟪b,D a⟫_ℂ := by
    rw [inner_conj_symm, ← D.adjoint_inner_right, hD, neg_apply, inner_neg_right]
  have htotal (a b : collisionCoreSubmodule x) : ⟪(b : x.H.E), totalAction g T B a⟫_ℂ =
      -(⟪(b : x.H.E),D (K a)⟫_ℂ + ⟪K b,D a⟫_ℂ)/4 := by
    obtain ⟨Ka, Kb, ha, hb, he⟩ := LowerClock.totalAction_entry g T B a b
    have ha' := collisionColumn_graph g (1 : Op x.H) (fun _ h => h) a
    have hb' := collisionColumn_graph g (1 : Op x.H) (fun _ h => h) b
    have hKa : K a = Ka := (graphValue ha' ha'.choose).symm.trans (graphValue ha ha'.choose)
    have hKb : K b = Kb := (graphValue hb' hb'.choose).symm.trans (graphValue hb hb'.choose)
    simpa only [hKa, hKb] using he
  rw [htotal u v, htotal v u]
  simp only [map_div₀, map_neg, map_add, map_ofNat, hinner]
  ring

theorem lowerClock_insideTotal_skew (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), lowerClock_insideTotal g T B u⟫_ℂ =
      -conj ⟪(u : x.H.E), lowerClock_insideTotal g T B v⟫_ℂ := by
  change ⟪(v : x.H.E), gate x B (totalAction g T B (gateCore B u))⟫_ℂ =
    -conj ⟪(u : x.H.E), gate x B (totalAction g T B (gateCore B v))⟫_ℂ
  rw [← (gate x B).adjoint_inner_left, ← (gate x B).adjoint_inner_left,
    (gate_isSelfAdjoint x B).adjoint_eq]
  exact lowerClock_totalAction_skew g T hT B (gateCore B u) (gateCore B v)

theorem lowerClock_spliceAction_skew (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (G : LowerClockGatedOperator p A ϑ d B) (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), lowerClock_spliceAction g T G u⟫_ℂ =
      -conj ⟪(u : x.H.E), lowerClock_spliceAction g T G v⟫_ℂ := by
  have hG : ⟪(v : x.H.E), G.op u⟫_ℂ = -conj ⟪(u : x.H.E), G.op v⟫_ℂ := by
    rw [inner_conj_symm, ← G.op.adjoint_inner_right, G.skew, neg_apply,
      inner_neg_right, neg_neg]
  change ⟪(v : x.H.E), totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u)⟫_ℂ =
    -conj ⟪(u : x.H.E), totalAction g T B v + (G.op v - lowerClock_insideTotal g T B v)⟫_ℂ
  rw [inner_add_right, inner_add_right, inner_sub_right, inner_sub_right,
    lowerClock_totalAction_skew g T hT B u v, lowerClock_insideTotal_skew g T hT B u v, hG,
    map_add, map_sub]
  ring

end QG.Scalar.Scattering
