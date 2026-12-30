import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

/-! The exact total lower-clock anticommutator on the common collision core. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Canonical.LowerClock
open ScalarModel RadialForms RadialGroup LogMass Recognition QG.Scalar.Scattering

variable {c : Constants} {x : Realized c}
variable {p : Packets x} {A : CollisionData} {full : Bool}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

theorem low_finiteCount (B : ℝ) {N : ℕ} {v : x.H.E} (hv : finiteCount x N v) :
    finiteCount x N (low x B v) := by
  unfold low
  rw [x.F.totalEnergy _ measurableSet_Ioo]
  exact charge_cut_count (measurable_fst measurableSet_Ioo) hv

theorem low_boundedEnergy (B : ℝ) (v : x.H.E) : boundedEnergy x B (low x B v) := by
  change (x.F.energy.P (Iic B) * x.F.energy.P (Ioo 0 B)) v =
    x.F.energy.P (Ioo 0 B) v
  rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Ioo,
    inter_eq_right.mpr (fun _ h => h.2.le)]

theorem low_idempotent (B : ℝ) : low x B * low x B = low x B := by
  simp only [low, ← x.F.energy.inter _ _ measurableSet_Ioo measurableSet_Ioo, inter_self]

theorem low_isSelfAdjoint (B : ℝ) : IsSelfAdjoint (low x B) :=
  x.F.energy.symm _ measurableSet_Ioo

theorem low_graph (g : GeneratorLaw p A full) (B : ℝ) {u v : x.H.E}
    (h : Graph x.K.operator u v) : Graph x.K.operator (low x B u) (low x B v) := by
  unfold low
  rw [x.F.totalEnergy _ measurableSet_Ioo]
  exact generator_charge g (measurable_fst measurableSet_Ioo) h

def totalRadial (T : Carrier x ϑ w) (B : ℝ) : Op x.H := low x B * T.op * low x B

theorem totalRadial_core (T : Carrier x ϑ w) (B : ℝ) {v : x.H.E} (hv : v ∈ collisionCore x) :
    totalRadial T B v ∈ collisionCore x := by
  obtain ⟨N, _, _, hc⟩ := hv
  exact ⟨N, B, low_boundedEnergy B _, low_finiteCount B (UpperClock.carrier_finiteCount T N
    (low_finiteCount B hc))⟩

theorem totalRadial_skew (T : Carrier x ϑ w) (B : ℝ) (hT : star T.op = -T.op) :
    star (totalRadial T B) = -totalRadial T B := by
  simp only [totalRadial, star_mul, (low_isSelfAdjoint B).star_eq, hT, neg_mul, mul_neg, mul_assoc]

open private columnDomain collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

/-- The two operator terms defining the lower total prescription act
on finite-count bounded-energy vectors without a domain extension. -/
def totalAction (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  let D := totalRadial T B
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g D (fun _ h => totalRadial_core T B h)
  (-(1 / 4 : ℂ)) • (D.toLinearMap.comp K₁ + K₂)

/-- The exact action gives the total form used verbatim in the lower splice. -/
theorem totalAction_entry (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (B : ℝ)
    (u v : collisionCoreSubmodule x) :
    totalEntry x (totalRadial T B) u v ⟪(v : x.H.E), totalAction g T B u⟫_ℂ := by
  let D := totalRadial T B
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g D (fun _ h => totalRadial_core T B h)
  have hu : Graph x.K.operator u (K₁ u) :=
    collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u
  have hv : Graph x.K.operator v (K₁ v) :=
    collisionColumn_graph g (1 : Op x.H) (fun _ h => h) v
  have hD : Graph x.K.operator (D u) (K₂ u) :=
    collisionColumn_graph g D (fun _ h => totalRadial_core T B h) u
  have hsym := realSymmetric x.K measurable_id
    (columnDomain g (1 : Op x.H) (fun _ h => h) v)
    (columnDomain g D (fun _ h => totalRadial_core T B h) u)
  change ⟪K₁ v, D u⟫_ℂ = ⟪(v : x.H.E), K₂ u⟫_ℂ at hsym
  refine ⟨K₁ u, K₁ v, hu, hv, ?_⟩
  change ⟪(v : x.H.E), (-(1 / 4 : ℂ)) • (D (K₁ u) + K₂ u)⟫_ℂ =
    -(⟪(v : x.H.E), D (K₁ u)⟫_ℂ + ⟪K₁ v, D u⟫_ℂ) / 4
  rw [inner_smul_right, inner_add_right, hsym]
  ring

end QG.Canonical.LowerClock
