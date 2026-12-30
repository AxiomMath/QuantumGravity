import QG.Scalar.Laboratory.Communication.Offers.ScaledBank
import QG.Scalar.Laboratory.Communication.Offers.ScaledStockCap
import QG.Scalar.Laboratory.Communication.Offers.BankProfiles

/-! The same sharp stock at the dilated stage uses reciprocal energy
and radius cuts, with the literal transported ordinary columns. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory.ScaledSharpStock

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary)
open ScaledBank ScaledLadders
open Scattering.FittedCartesianSymmetry
open private commute_carry from QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation

variable {c : Constants} {x : Realized c} {ι : Type} {m r : ℕ} {L D R : ℝ}
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι}
  {O : Ordinary A} {O' : Ordinary A'}
  {F : Canonical.Spares.Frame O m} {F' : Canonical.Spares.Frame O' m}
  {T : Columns x.H (Clock r → ℕ)} {B : DialBank x r}

/-- The carried stock is sharp for the transported ladder at energy D/L
and radius R/L, with both ordinary and mate row caps transported. -/
theorem sharpStock (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 1 ≤ L)
    (M : InstalledDialModes F r) (hq : F'.q = dilate L ∘ F.q) (hp : F'.p = dilate L ∘ F.p)
    (h : SignedBank.SharpStock M T D R B) :
    SignedBank.SharpStock (ScaledDial.modes M hL hq hp) (columns S L T) (D / L) (R / L)
      (bank S hF (zero_lt_one.trans_le hL) B) := by
  let U := S.scaling L
  let M' := ScaledDial.modes M hL hq hp
  have hPos := zero_lt_one.trans_le hL
  let B' := bank S hF hPos B
  have hModes : B'.f = M'.f := by
    funext s k
    rw [bank_f, ScaledDial.modes_f, h.modes]
  obtain ⟨hDisjoint, hLow⟩ := M'.forInstalledLowGram B' hModes
  refine ⟨hModes, ?_, ?_, hDisjoint, hLow, ?_, ?_, ?_, ?_⟩
  · intro hZero
    apply h.nonzero
    apply ContinuousLinearMap.ext
    intro v
    apply U.injective
    have hAt : B'.Q (U v) = 0 := DFunLike.congr_fun hZero (U v)
    rwa [bank_Q, carryAt, ← U.map_zero] at hAt
  · exact commute_carry U B.Q _ (sign_commute S hF hPos) h.sign
  · intro v
    rw [bank_Q, carryApply, columns_range]
    exact mem_image_of_mem U (h.zeroClock (U.symm v))
  · intro v
    rw [bank_Q, carryApply, ScaledStockCap.energyCutoff_scaling S hF hPos, h.stockCut]
  · intro s k v
    obtain ⟨hOrd, hMate⟩ := h.rowCut s k (U.symm v)
    rw [bank_V, carryApply, show D / L + c.hbar * (R / L) = (D + c.hbar * R) / L by ring,
      ← mate_commute S hF hPos, ScaledStockCap.energyCutoff_scaling S hF hPos,
      ScaledStockCap.energyCutoff_scaling S hF hPos, hOrd, hMate]
    exact ⟨rfl, rfl⟩
  · intro s k v
    rw [bank_V, bank_Q, carryApply, carryApply, h.ordinaryColumn]
    change U (T.V (occupiedClock (s, k) false)
      ((T.V 0).toContinuousLinearMap.adjoint (B.Q (U.symm v)))) =
      (columns S L T).V (occupiedClock (s, k) false)
        (((columns S L T).V 0).toContinuousLinearMap.adjoint (U (B.Q (U.symm v))))
    rw [columns_adjoint, columns_apply]

end QG.Scalar.Measurements.Laboratory.ScaledSharpStock
