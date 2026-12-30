import QG.Scalar.Scattering.Delay.DelayMaskAdjoints
import QG.Scalar.Scattering.Delay.DelayQuarticEntry
import QG.Canonical.RadialPulse
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint

/-! The actual fixed-piece delayed pulse generator and its signed limits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

open private delayWidthValid from QG.Scalar.Scattering.Delay.DelayTotalGenerator

variable {c : Constants} {x : Realized c}

/-- The bounded masked original quartic, taken at the exact energy cap
of the selected logarithmic momentum piece. -/
def delayPieceQuartic (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (n : ℕ) (a : ℤ) : Op x.H :=
  delayMaskedQuartic p A d.windows n (delayPieceEnergyCap c d.windows n a)

/-- The realized total log-mass carrier for all pieces of one delay design. -/
def delayPieceCarrier (x : Realized c) {M : UpperMesh} (d : Design c M)
    (ϑ : Cutoff) : Carrier x ϑ (fun j => some (d.d j)) :=
  occupationRadialCarrier x ϑ (fun j => some (d.d j)) (delayWidthValid d)

/-- The bounded delayed pulse generator on one exact number and logarithmic piece. -/
def delayCircleGenerator (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) : Op x.H :=
  (1 - Lna x d n a) * delayTotalUnsandwiched x d n a (delayPieceCarrier x d ϑ).op
    (delayPieceQuartic p A d n a) * (1 - Lna x d n a)

private theorem delayPna_boundedEnergy (x : Realized c) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (v : x.H.E) :
    boundedEnergy x (delayPieceEnergyCap c d.windows n a) (Pna x d n a v) := by
  let D := delayPieceEnergyCap c d.windows n a
  have hsub : Iic D ∩ Icc 0 D = Icc 0 D := inter_eq_right.mpr fun _ h => h.2
  have h := delayPna_energyProjection x d n a v
  unfold boundedEnergy
  rw [← h, ← mul_apply_eq_comp, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Icc,
    hsub, h]

/-- The bounded generator realizes the exact canonical circle entry,
including both spectator section integrability requirements. -/
theorem delayCircleGenerator_entry (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (k : ℕ) (a : ℤ) (u v : x.H.E) :
    Canonical.RadialPulse.circle A p d (delayPieceCarrier x d ϑ).op k a u v
      ⟪v, delayCircleGenerator p A d ϑ (2+k) a u⟫_ℂ := by
  let P := Pna x d (2+k) a
  let L := Lna x d (2+k) a
  let U := 1 - L
  let J := P * U
  let T := (delayPieceCarrier x d ϑ).op
  let K := delayPieceQuartic p A d (2+k) a
  let R := delayPieceEnergyCap c d.windows (2+k) a
  have hP : P.adjoint = P := (delayPna_selfAdjoint x d (2+k) a).adjoint_eq
  have hU : U.adjoint = U :=
    ((IsSelfAdjoint.one (Op x.H)).sub (delayLna_selfAdjoint x d (2+k) a)).adjoint_eq
  have hT : T.adjoint = -T := occupationRadialCarrier_adjoint x ϑ _ (delayWidthValid d)
  have hJ (w : x.H.E) : boundedEnergy x R (J w) ∧ x.F.number.P {((2+k : ℕ) : ℝ)} (J w) = J w :=
    ⟨delayPna_boundedEnergy x d (2+k) a (U w), delayPna_numberProjection x d (2+k) a (U w)⟩
  have h₁ := delayMaskedQuartic_entry p A d.windows k R (J u) (T (J v)) (Or.inl (hJ u))
  have h₂ := delayMaskedQuartic_entry p A d.windows k R (T (J u)) (J v) (Or.inr (hJ v))
  change _ ∧ _ ∧ (_ = _)
  refine ⟨h₁.1, h₂.1, ?_⟩
  let b := Canonical.RadialPulse.masked d (2 + k) (Canonical.RadialForms.entry p (pairKernel A c false))
  have he₁ : ⟪T (J v), K (J u)⟫_ℂ = Canonical.RadialForms.lifted x b k (J u) (T (J v)) := h₁.2
  have he₂ : ⟪J v, K (T (J u))⟫_ℂ = Canonical.RadialForms.lifted x b k (T (J u)) (J v) := h₂.2
  change _ = (Canonical.RadialForms.lifted x b k (J u) (T (J v)) -
    Canonical.RadialForms.lifted x b k (T (J u)) (J v)) / 4
  rw [← he₁, ← he₂]
  change ⟪v, (U * ((-1 / 4 : ℂ) • (P * (T * K + K * T) * P)) * U) u⟫_ℂ =
    (⟪T (J v), K (J u)⟫_ℂ - ⟪J v, K (T (J u))⟫_ℂ) / 4
  simp only [mul_apply_eq_comp, smul_apply, J, map_smul, add_apply,
    inner_smul_right]
  rw [← U.adjoint_inner_left, hU, ← P.adjoint_inner_left, hP,
    ← T.adjoint_inner_right, hT, neg_apply, inner_neg_right, inner_add_right]
  ring

/-- Free comparison of the exact bounded fixed-piece canonical circle
generator in every real power graph of physical free energy. -/
theorem delayCircleGenerator_graph_tendsto (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (s : ℝ)
    (out : Bool) (v : x.H.E) :
    let K := delayPieceQuartic p A d n a
    let Y := (-(if out then Complex.I else -Complex.I) / 2) • (Pna x d n a * K * Pna x d n a)
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power s)
        (delayFreeConjugate x (delayCircleGenerator p A d ϑ n a) t v - Y v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) :=
  delayTotalGenerator_graph_tendsto x d n a s ϑ (delayPieceQuartic p A d n a)
    (delayMaskedQuartic_free_commute p A d.windows n _) out v

end QG.Scalar.Scattering
