import QG.Scalar.BlackHoles.Records.Memory.JoinOldRemoval
import QG.Scalar.BlackHoles.Records.Memory.CappedRemovalTransport

/-! Transport errors for the physical old-digit and body section array. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open private insertJoinDigits insertJoinDigits_eq_iff joinDigit joinSpectatorDigit from QG.Scalar.BlackHoles.Records.Memory.JoinOldMemorySections
open private joinChargedColumn JoinModes JoinCap from QG.Scalar.BlackHoles.Records.Memory.JoinOldRemoval
open private registerSector from QG.Scalar.BlackHoles.Records.Memory.JoinSpectralGibbs

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := JoinModes (Q := Q)

private def oldJointDigits (Q : Plan M A i h d ε C δ) :
    CutString (joinOldSpectator Q) × CutString (joinOnlyPart Q) ≃ OldString Q.radiation :=
  ⟨fun p => insertJoinDigits Q p.1 p.2, fun w => (joinSpectatorDigit Q w, joinDigit Q w),
    fun p => by
      have hp := (insertJoinDigits_eq_iff Q p.1 p.2 (insertJoinDigits Q p.1 p.2)).mp rfl
      exact Prod.ext hp.2.symm hp.1.symm,
    fun w => (insertJoinDigits_eq_iff Q _ _ w).mpr ⟨rfl, rfl⟩⟩

set_option maxHeartbeats 1000000 in
theorem oldJoinSection_mass (Q : Plan M A i h d ε C δ) (v : (OldRegister Q.radiation).E) :
    ∑ a : CutString (joinOldSpectator Q), ‖oldJoinSection Q a v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hentry (a : CutString (joinOldSpectator Q)) (b : CutString (joinOnlyPart Q)) :
      ⟪ket b, oldJoinSection Q a v⟫_ℂ = ⟪ket (insertJoinDigits Q a b), v⟫_ℂ := by
    rw [oldJoinSection, ContinuousLinearMap.adjoint_inner_right]
    change ⟪labelIso (insertJoinDigits Q a) (ket b), v⟫_ℂ = _
    rw [labelIso_ket]
  calc
    _ = ∑ a : CutString (joinOldSpectator Q), ∑ b : CutString (joinOnlyPart Q),
        ‖⟪ket (insertJoinDigits Q a b), v⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [← hentry]
      exact ((EuclideanSpace.basisFun (CutString (joinOnlyPart Q)) ℂ).sum_sq_norm_inner_right
        (oldJoinSection Q a v)).symm
    _ = ∑ b : OldString Q.radiation, ‖⟪ket b, v⟫_ℂ‖ ^ 2 := by
      let f (p : CutString (joinOldSpectator Q) × CutString (joinOnlyPart Q)) :=
        ‖⟪ket (insertJoinDigits Q p.1 p.2), v⟫_ℂ‖ ^ 2
      change (∑ a, ∑ b, f (a, b)) = _
      rw [← Fintype.sum_prod_type f]
      exact Fintype.sum_equiv (oldJointDigits Q) f _ fun _ => rfl
    _ = _ := (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).sum_sq_norm_inner_right v

set_option maxHeartbeats 1100000 in
/-- Selecting the ordinary rotated coordinates discards part of an
orthonormal expansion and hence contracts the Hilbert norm. -/
theorem joinOrdinaryColumn_norm_le (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (v : (Register (CutString (joinOnlyPart Q))).E) : ‖joinOrdinaryColumn V U v‖ ≤ ‖v‖ := by
  let L := centralFinalCutLabels V (joinOnlyPart Q)
  let cap := CappedNumberString (Modes (Q := Q)) V.oldReceipt.cap
  let z := joinChargedColumn V v
  let b := joinSpectralBasis V U
  let e : cap ↪ ↥L := ⟨fun a => (joinNumberEquiv V).symm (Sum.inl a),
    (joinNumberEquiv V).symm.injective.comp Sum.inl_injective⟩
  have hcharged : ‖z‖ ≤ ‖v‖ := by
    let E := (labelInclusion L).toContinuousLinearMap
    have hE : ‖E‖ ≤ 1 := (labelInclusion L).norm_toContinuousLinearMap_le
    calc
      ‖z‖ ≤ ‖E.adjoint‖ * ‖v‖ := E.adjoint.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.adjoint.norm_map E ▸ hE) (norm_nonneg v)
      _ = _ := one_mul _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∑ a : cap, ‖⟪b (e a), z⟫_ℂ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    _ = ∑ a ∈ Finset.univ.image e, ‖⟪b a, z⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    _ ≤ ∑ a : ↥L, ‖⟪b a, z⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ‖z‖ ^ 2 := b.sum_sq_norm_inner_right z
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hcharged 2

private theorem joinOrdinaryColumn_sub (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (v w : (Register (CutString (joinOnlyPart Q))).E) :
    joinOrdinaryColumn V U (v - w) = joinOrdinaryColumn V U v - joinOrdinaryColumn V U w := by
  apply PiLp.ext
  intro a
  change ⟪_, joinChargedColumn V (v - w)⟫_ℂ = ⟪_, joinChargedColumn V v⟫_ℂ - ⟪_, joinChargedColumn V w⟫_ℂ
  simp only [joinChargedColumn, map_sub, inner_sub_right]

/-- Apply the same physical removal map to any family of old-digit
vectors on the admitted body grid. -/
def joinRemovalFrom (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (v : Fin (D d R Q.start) → (OldRegister Q.radiation).E) (a : JoinOldRemovalIndex V) :
    (Register (Modes (Q := Q))).E :=
  U (cappedRemovalColumn V.oldReceipt.cap (joinOrdinaryColumn V U
    (oldJoinSection Q a.2.1 (v a.1))) a.2.2)

private theorem cappedRemovalColumn_sub {I : Type} [Fintype I] (N : ℕ)
    (v w : (Register (CappedNumberString I N)).E) (a : CappedRemovalIndex I N) :
    cappedRemovalColumn N (v - w) a = cappedRemovalColumn N v a - cappedRemovalColumn N w a := by
  rw [cappedRemovalColumn, cappedRemovalColumn, cappedRemovalColumn, ← map_sub]
  congr 1
  apply PiLp.ext
  intro i
  simp only [cappedNumberSector, registerSector, map_sub, PiLp.sub_apply]

private theorem sum_transport {J A K : Type} [Fintype J] [Fintype A] [Fintype K]
    (C : ℝ) (u : J → ℝ) (s : J → A → ℝ) (f : J → A → K → ℝ)
    (hs : ∀ j, (∑ a, s j a) = u j)
    (hf : ∀ j a, (∑ k, f j a k) ≤ C * s j a) :
    (∑ a : J × A × K, f a.1 a.2.1 a.2.2) ≤ C * ∑ j, u j := by
  rw [Fintype.sum_prod_type' (fun j (a : A × K) => f j a.1 a.2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type' (f j), ← hs j, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hf j a

private def finiteColumnNorm {I : Type} (F : Fintype I) (z : EuclideanSpace ℂ I) : ℝ :=
  letI := F
  ‖z‖

private theorem finiteColumnNorm_eq {I : Type} (F G : Fintype I) (z : EuclideanSpace ℂ I) :
    finiteColumnNorm F z = finiteColumnNorm G z :=
  congrArg (fun inst => finiteColumnNorm inst z) (Subsingleton.elim F G)

private theorem weightedRemoval_le_of_section_contract
    {J A I : Type} [Fintype J] [Fintype A] [Fintype I]
    (N : ℕ) (U : Unitary (Register I) (Register I)) (S : Op (Register I))
    (Fcap : PLift (Fintype (CappedNumberString I N)))
    (total : J → ℝ) (mass : J → A → ℝ) (z : J → A → (Register (CappedNumberString I N)).E)
    (hmass : ∀ j, (∑ a, mass j a) = total j)
    (hcontract : ∀ j a, finiteColumnNorm Fcap.down (z j a) ^ 2 ≤ mass j a) :
    (∑ a : J × A × CappedRemovalIndex I N, ‖S (U (cappedRemovalColumn N (z a.1 a.2.1) a.2.2))‖ ^ 2) ≤
      (‖S‖ ^ 2 * (N : ℝ)) * ∑ j, total j := by
  let term (j : J) (a : A) (k : CappedRemovalIndex I N) :=
    ‖S (U (cappedRemovalColumn N (z j a) k))‖ ^ 2
  let cost := ‖S‖ ^ 2 * (N : ℝ)
  have hc : 0 ≤ cost := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  apply sum_transport cost total mass term hmass
  intro j a
  have hn := finiteColumnNorm_eq (inferInstance : Fintype (CappedNumberString I N)) Fcap.down (z j a)
  have hs : ‖z j a‖ ^ 2 ≤ mass j a := (congrArg (fun x : ℝ => x ^ 2) hn).le.trans (hcontract j a)
  exact (cappedRemoval_weighted_le N U S (z j a)).trans
    (mul_le_mul_of_nonneg_left hs hc)

set_option maxHeartbeats 500000 in
/-- The installed removal array costs at most the cap and squared heat
operator norm times the squared input norm. The sum retains the actual body
and complementary old digits. -/
theorem joinRemovalFrom_weighted_le (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q))))
    (v : Fin (D d R Q.start) → (OldRegister Q.radiation).E) :
    ∑ a : JoinOldRemovalIndex V, ‖S (joinRemovalFrom V U v a)‖ ^ 2 ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * ∑ j, ‖v j‖ ^ 2 := by
  let z (j : Fin (D d R Q.start)) (a : CutString (joinOldSpectator Q)) : (Register (JoinCap V)).E :=
    joinOrdinaryColumn V U (oldJoinSection Q a (v j))
  let mass (j : Fin (D d R Q.start)) (a : CutString (joinOldSpectator Q)) :=
    ‖oldJoinSection Q a (v j)‖ ^ 2
  have hmass (j : Fin (D d R Q.start)) : ∑ a, mass j a = ‖v j‖ ^ 2 := oldJoinSection_mass Q (v j)
  let Fcap : Fintype (JoinCap V) := inferInstance
  have hcontract (j : Fin (D d R Q.start)) (a : CutString (joinOldSpectator Q)) :
      finiteColumnNorm Fcap (z j a) ^ 2 ≤ mass j a :=
    pow_le_pow_left₀ (norm_nonneg _) (joinOrdinaryColumn_norm_le V U (oldJoinSection Q a (v j))) 2
  have hweighted := weightedRemoval_le_of_section_contract (I := Modes (Q := Q)) V.oldReceipt.cap U S
    ⟨Fcap⟩ (fun j => ‖v j‖ ^ 2) mass z hmass hcontract
  refine le_trans ?_ hweighted
  apply Eq.le
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  exact congrArg (fun f => @Fintype.elems _ f) (Subsingleton.elim _ _)

set_option maxHeartbeats 1700000 in
theorem joinOldRemoval_weighted_difference_le (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q)))) (v : Letters.E)
    (comparison : Fin (D d R Q.start) → (OldRegister Q.radiation).E) :
    ∑ a : JoinOldRemovalIndex V, ‖S (joinOldRemovalColumn V U v a - joinRemovalFrom V U comparison a)‖ ^ 2 ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * ∑ j, ‖admittedOldDigitVector V v j - comparison j‖ ^ 2 := by
  have he (a : JoinOldRemovalIndex V) :
      joinOldRemovalColumn V U v a - joinRemovalFrom V U comparison a =
        joinRemovalFrom V U (fun j => admittedOldDigitVector V v j - comparison j) a := by
    rw [joinOldRemovalColumn, joinRemovalFrom, joinRemovalFrom]
    rw [← U.map_sub, ← cappedRemovalColumn_sub, ← joinOrdinaryColumn_sub, ← map_sub]
  simp_rw [he]
  exact joinRemovalFrom_weighted_le V U S _

end QG.Scalar.Records
