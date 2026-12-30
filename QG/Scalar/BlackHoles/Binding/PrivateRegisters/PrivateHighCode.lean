import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateStage
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateHighAction
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMeshMoments

/-! A common physical digit on the original Fock space. The moment
matrix comes from the actual momentum law of any one of its letters.
The same vectors give both spectral moments of the hard filling price. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder

namespace QG.Scalar.Binding.PrivateHighCode

open QG.Canonical.BindingRanges (scale)
open QG.Scalar.Records (ket_inner)
open MovingFillingFamilies (RowCell)
open PrivateTaylor (Moment ball monomial momentum)
open PrivateMesh (MeshIndex projection spectrum)
open PrivateStage (radix)
open private monomialSymbol_bb momentum_measurable from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor

variable {c : Constants} {radius : Radius} {p : Body.Calibration radius} {x : Realized c}
    {k m : ℕ} {L : ℝ}

/-- Real joint moment, with every occurrence of a Cartesian coordinate counted. -/
def moment (x : Realized c) (L : ℝ) (a b : Moment k) (v : x.H.E) : ℝ :=
  ∫ z, if momentum c z ∈ ball L then
    (∏ i, momentum c z (a.2 i)) * (∏ j, momentum c z (b.2 j)) else 0 ∂x.F.charge.law v

theorem moment_eq (x : Realized c) (L : ℝ) (a b : Moment k) (v : x.H.E) :
    ⟪monomial x L a v, monomial x L b v⟫_ℂ = (moment x L a b v : ℂ) := by
  have hb (d : Moment k) := QG.Boson.bb_comp (monomialSymbol_bb L d) (momentum_measurable c)
  rw [monomial, monomial, boundedPair x.F.charge (hb a) (hb b),
    boundedDiag _ (bbMul (bbStar (hb a)) (hb b)), moment, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : momentum c z ∈ ball L <;>
    simp [PrivateTaylor.monomialSymbol, h]

private theorem projection_entry (p : Body.Calibration radius) (x : Realized c)
    (a : ℝ) (i : MeshIndex a) (v : x.H.E) :
    ⟪v, projection p x a i v⟫_ℂ = (‖projection p x a i v‖^2 : ℝ) := by
  have hp := PrivateMesh.projection_isProjection p x a i
  let P := projection p x a i
  have id : P (P v) = P v := DFunLike.congr_fun hp.2 v
  have he : ⟪P v,P v⟫_ℂ = ⟪v,P v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hp.1.adjoint_eq, id]
  rw [← he, inner_self_eq_norm_sq_to_K]
  simp [P]

/-- The carrier contains the digit and the full moment Gram, with the
calibrated energy mesh compressed on those same vectors. -/
structure Code (p : Body.Calibration radius) (x : Realized c) (m k : ℕ) (L : ℝ) where
  digit : RowCell m → Iso (Dits (radix k m)) x.H
  cut : ∀ i v, RowMomentum.cut x (ball L) (digit i v) = digit i v
  band : ∀ i v, (spectrum p x (scale m)).P (Set.Icc 0 (4 * scale m)) (digit i v) = digit i v
  across : ∀ i j, i ≠ j → ∀ (a b : Moment k) q r,
    ⟪monomial x L a (digit i (ket q)), monomial x L b (digit j (ket r))⟫_ℂ = 0
  gram : ∀ i (a b : Moment k) q v u,
    ⟪monomial x L a (digit i v), monomial x L b (digit i u)⟫_ℂ =
      (moment x L a b (digit i (ket q)) : ℂ) * ⟪v,u⟫_ℂ
  mesh : ∀ i j q v u,
    ⟪digit i v, projection p x (scale m) j (digit i u)⟫_ℂ =
      (↑(‖projection p x (scale m) j (digit i (ket q))‖^2) : ℂ) * ⟪v,u⟫_ℂ

set_option maxHeartbeats 800000 in
/-- Select all cells at a scale once, inside the given physical subspaces. -/
theorem select (p : Body.Calibration radius) (x : Realized c) (hk : 0 < k)
    (S : RowCell m → Submodule ℂ x.H.E)
    (hfit : ∀ i, PrivateStage.cost k m < Module.finrank ℂ (S i))
    (hcut : ∀ i, ∀ v ∈ S i, RowMomentum.cut x (ball L) v = v)
    (hband : ∀ i, ∀ v ∈ S i, (spectrum p x (scale m)).P (Set.Icc 0 (4 * scale m)) v = v) :
    ∃ Z : Code p x m k L, ∀ i v, Z.digit i v ∈ S i := by
  let := Fintype.ofFinite (RowCell m)
  let T (_ : RowCell m) (a : Moment k) := monomial x L a
  let P (_ : RowCell m) := projection p x (scale m)
  have hcost (i) := hfit i
  simp only [PrivateStage.cost, Nat.card_eq_fintype_card] at hcost
  obtain ⟨V, M, μ, hv, ho, hm, hμ⟩ := PrivateCodes.select S T P (PrivateStage.radix_pos hk m) hcost
  refine ⟨⟨V,fun i v => hcut i _ (hv i v),fun i v => hband i _ (hv i v),ho,?_,?_⟩,hv⟩
  · intro i a b q v u
    have hq := hm i a b (ket q) (ket q)
    dsimp only [T] at hq
    rw [moment_eq, ket_inner, ite_eq_left rfl, mul_one] at hq
    rw [hq]
    exact hm i a b v u
  · intro i j q v u
    have hq := hμ i j (ket q) (ket q)
    dsimp only [P] at hq
    rw [projection_entry, ket_inner, ite_eq_left rfl, mul_one] at hq
    rw [hq]
    exact hμ i j v u

variable (Z : Code p x m k L)

/-- Literal hard price on the high shell, including domain membership. -/
theorem first_moment (hm : 0 < m) (i : RowCell m) (q : Fin (radix k m)) :
    ∃ e : ℝ, ∀ u, ∃ y,
      Graph (spectrum p x (scale m)).operator (Z.digit i u) y ∧
      ∀ v, ‖⟪Z.digit i v, y⟫_ℂ - (e : ℂ) * ⟪v,u⟫_ℂ‖ ≤
        Real.exp (-scale m) * (‖u‖ * ‖v‖) :=
  PrivateMeshMoments.first_moment p x (pow_pos (Nat.cast_pos.mpr hm) _) (Z.digit i) (Z.band i)
    (fun j => ‖projection p x (scale m) j (Z.digit i (ket q))‖^2) (fun j => Z.mesh i j q)

/-- The centre can be chosen after the common code. -/
theorem centered_second_moment (hm : 0 < m) (i : RowCell m) (q : Fin (radix k m)) (b : ℝ) :
    ∃ e : ℝ, ∀ u, ∃ y,
      Graph (PrivateMeshMoments.centeredSecond b (spectrum p x (scale m))) (Z.digit i u) y ∧
      ∀ v, ‖⟪Z.digit i v, y⟫_ℂ - (e : ℂ) * ⟪v,u⟫_ℂ‖ ≤
        ((8 * scale m + 2 * |b|) * Real.exp (-scale m)) * (‖u‖ * ‖v‖) :=
  PrivateMeshMoments.centered_second_moment p x (pow_pos (Nat.cast_pos.mpr hm) _) (Z.digit i) (Z.band i)
    (fun j => ‖projection p x (scale m) j (Z.digit i (ket q))‖^2) (fun j => Z.mesh i j q) b

open PrivateHighAction (row generator)
open QG.Canonical.Exchange (ExchangeRegister)

/-- One bounded simultaneous physical generator for all the cell labels
and all their complete address rows, on arbitrary two-register input. -/
theorem exchange {d : ℕ} {K : Hilbert} (J : Split x.H (Dits d) K)
    (σ : RowCell m → Fin 8) (hk : 0 < k) (hL : 0 ≤ L) :
    ∃ G : Op K, 0 ≤ G ∧ IsSelfAdjoint G ∧ ‖G‖ ≤ Real.pi ∧
      ∀ i β (h : PrivateRows.Full (radix k m) d (σ i) β),
        let V := row J (Z.digit i) (σ i) h
        ∀ positive X, ‖X‖ * L ≤ 1/2 → ∀ v : (ExchangeRegister d).E,
          let R := J.left.pull (PrivateTaylor.phaseOp x positive X)
          ‖G (R (V v)) - R (V (PrivateLogical.generator d v))‖ ≤
            2 * Real.pi * (‖X‖ * L)^(k+1) * ‖v‖ := by
  let q : Fin (radix k m) := ⟨0, PrivateStage.radix_pos hk m⟩
  let M (i : RowCell m) (a b : Moment k) := (moment x L a b (Z.digit i (ket q)) : ℂ)
  obtain ⟨U,hU,_,hact⟩ := PrivateHighAction.lift J (ord := fun _ => k)
    (lim := fun _ => L) (sz := fun _ => radix k m) Z.digit σ M Z.cut Z.across
    (fun i a b => Z.gram i a b q)
  obtain ⟨hp,hs,hn⟩ := PrivateHighAction.bounds hU
  refine ⟨generator U, hp, hs, hn, ?_⟩
  intro i β h _ positive X hX v
  exact PrivateHighAction.recoil J h U (Z.cut i) (hact i β h).1 (hact i β h).2
    positive X hL hX v

end QG.Scalar.Binding.PrivateHighCode
