import QG.Scalar.Scattering.Delay.DelayStarLimit
import QG.Scalar.Scattering.Delay.DelayPulseAssembly

/-! The physical delayed pulse with both exact piece generators. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private circleEndGenerator from QG.Scalar.Scattering.Delay.DelayCircleMeshLimit

private theorem delayPna_low_count (d : Design c M) (m : ℕ) (a : ℤ) (hm : m < 2) :
    Pna x d m a = 0 := by
  ext v : 1
  apply wave_extensionality x.F
  intro j
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have h0 : x.F.wave j (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa [S] using S.wave_smul j 0 v
  filter_upwards [delayPna_wave x d m a v j, h0] with k hk hz
  have h : k ∉ delaySinglePieceSet c d m a j := by
    by_cases h : m = j
    · subst j
      simp only [delaySinglePieceSet, dite_true]
      intro hs
      have hcount : 5 ≤ m := hs.1.1
      omega
    · simp [delaySinglePieceSet, h]
  rw [hk, Set.indicator_of_notMem h, zero_apply, hz]
  rfl

private def activeMeshGenerator (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (i : Piece) : Op x.H :=
  if 2 ≤ i.1 then delayStarGenerator p A d ϑ (i.1 - 2) i.2 else 0

private theorem activeMeshGenerator_skew (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (i : Piece) : activeMeshGenerator p A d ϑ i ∈ skewAdjoint (Op x.H) := by
  unfold activeMeshGenerator
  split
  · exact delayStarGenerator_skew p A d ϑ _ _
  · exact (skewAdjoint (Op x.H)).zero_mem

private theorem activeMeshGenerator_support (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (i : Piece) :
    P d i * activeMeshGenerator p A d ϑ i = activeMeshGenerator p A d ϑ i ∧
      activeMeshGenerator p A d ϑ i * P d i = activeMeshGenerator p A d ϑ i := by
  rcases i with ⟨j,a⟩
  by_cases h : 2 ≤ j
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [activeMeshGenerator, Prod.fst, Prod.snd, h, ite_true, Nat.add_sub_cancel_left] using
      delayStarGenerator_support p A d ϑ n a
  · simp only [activeMeshGenerator, h, ite_false, mul_zero, zero_mul, and_self]

private theorem activeMeshGenerator_free_tendsto (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (out : Bool) (i : Piece) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (activeMeshGenerator p A d ϑ i) t v) (times out)
      (𝓝 (circleEndGenerator p A d out i v)) := by
  rcases i with ⟨j,a⟩
  by_cases h : 2 ≤ j
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [activeMeshGenerator, circleEndGenerator, Prod.fst, Prod.snd, h, ite_true,
      Nat.add_sub_cancel_left] using delayStarGenerator_free_tendsto p A d ϑ n a out v
  · have hp : P (x := x) d (j,a) = 0 := delayPna_low_count d j a (lt_of_not_ge h)
    simpa only [activeMeshGenerator, Prod.fst, h, ite_false, circleEndGenerator, hp,
      delayFreeConjugate_apply, zero_apply, map_zero, zero_mul, smul_zero] using
      (tendsto_const_nhds (x := (0 : x.H.E)) (f := times out))

/-- The ordered product of the exact active-star and delayed-circle
piece exponentials, with identity off the selected mesh. -/
def delayPhysicalPulse (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff) :
    Unitary x.H x.H :=
  delayPulseMesh p A d ϑ (activeMeshGenerator p A d ϑ) (activeMeshGenerator_skew p A d ϑ)
    (activeMeshGenerator_support p A d ϑ) false

theorem delayPhysicalPulse_homogeneousGraph (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) :
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (delayPhysicalPulse p A d ϑ v) y :=
  delayPulseMesh_homogeneousGraph p A d ϑ (activeMeshGenerator p A d ϑ) (activeMeshGenerator_skew p A d ϑ)
    (activeMeshGenerator_support p A d ϑ) false q hw

/-- Both the physical pulse and its inverse have trivial free translates
at either end in every homogeneous energy graph. -/
theorem delayPhysicalPulse_homogeneous_tendsto (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (out inverse : Bool) (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) :
    let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
        (x.F.free (-t) (U (x.F.free t v)) - v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  have h := delayPulseMesh_homogeneous_tendsto p A d ϑ (activeMeshGenerator p A d ϑ)
    (activeMeshGenerator_skew p A d ϑ) (activeMeshGenerator_support p A d ϑ)
    out inverse q hw (activeMeshGenerator_free_tendsto p A d ϑ out)
  cases inverse
  · exact h
  · simpa only [ite_true, delayPhysicalPulse, delayPulseMesh_inverse, Bool.not_false] using h

end QG.Scalar.Scattering
