import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Canonical.RadialProduct
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Spectral.Transport

/-! The graph end limits of the prescribed six-factor radial product. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Canonical.RadialProduct
open ScalarModel RadialGroup Recognition QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- A collision phase restricted to a projection, with identity on its complement. -/
def collisionOn (P K : Op x.H) : Op x.H := 1 - P + K * P

private theorem collisionOn_complement_mul (P K : Op x.H)
    (hP : P * P = P) (hK : Commute P K) :
    collisionOn (1 - P) K * collisionOn P K = K := by
  have hPK : P * (K * P) = K * P := by rw [← mul_assoc, hK.eq, mul_assoc, hP]
  have h₁ : P * collisionOn P K = K * P := by
    rw [collisionOn, mul_add, mul_sub, mul_one, hP, sub_self, zero_add, hPK]
  have h₂ : (1 - P) * collisionOn P K = 1 - P := by
    rw [sub_mul, one_mul, h₁, collisionOn, add_sub_cancel_right]
  rw [collisionOn, sub_sub_cancel]
  change (P + K * (1 - P)) * collisionOn P K = K
  rw [add_mul, mul_assoc, h₁, h₂, mul_sub, mul_one, add_sub_cancel]

/-- The graph bounds required in the forward and inverse product. -/
def Data.EndGraphBounds (R : Data p A f) (out : Bool) : Prop :=
  ∀ U ∈ [R.pulse.apply, R.upper.fit.map, R.low.shift.run 1, R.low.insert.run 1,
    R.upper.frame.swap, R.upper.insert.run 1],
    UniformTranslateGraphBound x U out ∧ UniformTranslateGraphBound x U.symm out

private theorem collision_preserves_power_domains (t : ℝ)
    (ht : Transported x.F.energy x.F.energy (collisionUnitary x t)) :
    PreservesPowerDomains x (collision x t) := by
  intro q _ v
  let g (e : ℝ) : ℂ := ((1 + e) ^ q : ℝ)
  have hg : Measurable g := by unfold g; fun_prop
  have h : Graph (x.F.energy.mult g) v (x.F.energy.power q v) := ⟨v.property, rfl⟩
  exact ((QG.Spectral.transportGraph ht hg _ _).mp h).choose

/-- The two insertion limits on the complementary free-energy projections yield the
full radial end limits, with the inverse obtained using the bounds for the reversed product. -/
theorem Data.radialEnds_of_insertion_limits (R : Data p A f)
    (henergy : ∀ t, Transported x.F.energy x.F.energy (collisionUnitary x t))
    (hgraph : ∀ out, R.EndGraphBounds out)
    (hlow : ∀ out, let phase : ℝ := if out then -1/2 else 1/2
      translates x (R.low.insert.run 1) out
        (collisionOn (LowerClock.low x (c.mass * R.M.B)) (collision x phase)))
    (hupper : ∀ out, let phase : ℝ := if out then -1/2 else 1/2
      translates x (R.upper.insert.run 1) out
        (collisionOn (1 - LowerClock.low x (c.mass * R.M.B)) (collision x phase))) :
    RadialEnds f := by
  intro out
  let phase : ℝ := if out then -1/2 else 1/2
  change translates x f.radial out (collision x phase) ∧
    translates x f.radial.symm out (collision x (-phase))
  let P := LowerClock.low x (c.mass * R.M.B)
  let K := collision x phase
  let p := R.pulse.apply
  let m := R.upper.fit.map
  let s := R.low.shift.run 1
  let l := R.low.insert.run 1
  let r := R.upper.frame.swap
  let u := R.upper.insert.run 1
  have hp : UniformTranslateGraphBound x p out ∧ UniformTranslateGraphBound x p.symm out :=
    hgraph out p (by simp [p])
  have hm : UniformTranslateGraphBound x m out ∧ UniformTranslateGraphBound x m.symm out :=
    hgraph out m (by simp [m])
  have hs : UniformTranslateGraphBound x s out ∧ UniformTranslateGraphBound x s.symm out :=
    hgraph out s (by simp [s])
  have hl : UniformTranslateGraphBound x l out ∧ UniformTranslateGraphBound x l.symm out :=
    hgraph out l (by simp [l])
  have hr : UniformTranslateGraphBound x r out ∧ UniformTranslateGraphBound x r.symm out :=
    hgraph out r (by simp [r])
  have hu : UniformTranslateGraphBound x u out ∧ UniformTranslateGraphBound x u.symm out :=
    hgraph out u (by simp [u])
  have h₁ := translates_trans_controlled (R.pulseEnds out).1 (R.upper.fit.ends out).1 hp.1 hm.1
  have h₂ := translates_trans_controlled h₁.1 (R.shiftEnds out).1 h₁.2 hs.1
  have h₃ := translates_trans_controlled h₂.1 (hlow out) h₂.2 hl.1
  have h₄ := translates_trans_controlled h₃.1 (R.swapEnds out).1 h₃.2 hr.1
  have h₅ := translates_trans_controlled h₄.1 (hupper out) h₄.2 hu.1
  have hP : P * P = P := by
    unfold P LowerClock.low
    rw [← x.F.energy.inter _ _ measurableSet_Ioo measurableSet_Ioo, Set.inter_self]
  have hPK : Commute P K := by
    apply ContinuousLinearMap.ext
    intro v
    exact (henergy phase _ measurableSet_Ioo v).symm
  have hproduct : f.radial = ((((p.trans m).trans s).trans l).trans r).trans u := by
    apply LinearIsometryEquiv.ext
    intro v
    exact R.product v
  have hforward : translates x f.radial out K := by
    rw [hproduct]
    have h := h₅.1
    simp only [mul_one, one_mul] at h
    change translates x (((((p.trans m).trans s).trans l).trans r).trans u) out
      (collisionOn (1 - P) K * collisionOn P K) at h
    rw [collisionOn_complement_mul P K hP hPK] at h
    exact h
  have hinverse : UniformTranslateGraphBound x f.radial.symm out := by
    rw [hproduct]
    simp only [LinearIsometryEquiv.symm_trans]
    exact hu.2.trans (hr.2.trans (hl.2.trans (hs.2.trans (hm.2.trans hp.2))))
  refine ⟨hforward, translates_symm hforward ?_ hinverse
    (collision_preserves_power_domains (-phase) (henergy (-phase)))⟩
  intro v
  change collision x phase (collision x (-phase) v) = v
  rw [collision_add, add_neg_cancel]
  change x.K.bounded (wave 0) v = v
  rw [waveZero, boundedOne]

/-- The collision generator law supplies the energy transport used by the product theorem. -/
theorem Data.radialEnds_of_generator (R : Data p A f) {full : Bool}
    (g : GeneratorLaw p A full) (hgraph : ∀ out, R.EndGraphBounds out)
    (hlow : ∀ out, let phase : ℝ := if out then -1/2 else 1/2
      translates x (R.low.insert.run 1) out
        (collisionOn (LowerClock.low x (c.mass * R.M.B)) (collision x phase)))
    (hupper : ∀ out, let phase : ℝ := if out then -1/2 else 1/2
      translates x (R.upper.insert.run 1) out
        (collisionOn (1 - LowerClock.low x (c.mass * R.M.B)) (collision x phase))) :
    RadialEnds f :=
  R.radialEnds_of_insertion_limits (collision_energy g) hgraph hlow hupper

end QG.Canonical.RadialProduct
