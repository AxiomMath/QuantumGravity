import QG.Scalar.Laboratory.Communication.Offers.ScaledPackets
import QG.Scalar.Laboratory.Communication.Offers.ScaledDial
import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation

/-! The fixed dial bank is carried by the original Fock dilation. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledBank

open ScalarModel Boson Recognition Canonical.Timing
open ScalarModel.Lab (Frequency)
open ScaledPackets
open private dilate_annular from QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
open private species_scale from QG.Scalar.Laboratory.Communication.Controllers.SpareDilation
open private dilate_mate_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private scaling_sign scaling_mate commute_carry from QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation

variable {c : Constants} {x : Realized c} {r : ℕ} {L : ℝ}

theorem sign_commute (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L) :
    Function.Commute (S.scaling L) x.θ.boundary.symmetry.sign := by
  have hScale : x.F.scaling L = S.scaling L := by
    rw [hF]
    rfl
  rw [← hScale]
  exact scaling_sign hL

theorem mate_commute (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L) :
    Function.Commute (S.scaling L) x.θ.boundary.symmetry.mate := by
  have hScale : x.F.scaling L = S.scaling L := by
    rw [hF]
    rfl
  rw [← hScale]
  exact scaling_mate hL

private theorem adjoint_carry_at (U : Unitary x.H x.H) (Q : Op x.H) (v : x.H.E) :
    (carry U Q).adjoint (U v) = U (Q.adjoint v) := by
  rw [← carryAdj, carryAt]

private theorem selfAdjoint_carry (U : Unitary x.H x.H) {Q : Op x.H}
    (hQ : IsSelfAdjoint Q) : IsSelfAdjoint (carry U Q) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [← carryAdj, ContinuousLinearMap.isSelfAdjoint_iff'.mp hQ]

private theorem finite_range_carry (U : Unitary x.H x.H) (Q : Op x.H)
    [Module.Finite ℂ (LinearMap.range Q.toLinearMap)] :
    Module.Finite ℂ (LinearMap.range (carry U Q).toLinearMap) := by
  have hRange (v : LinearMap.range Q.toLinearMap) :
      U (v : x.H.E) ∈ LinearMap.range (carry U Q).toLinearMap := by
    obtain ⟨w, hw⟩ := v.property
    exact ⟨U w, (carryAt U Q w).trans (congrArg U hw)⟩
  let F := (U.toLinearMap.domRestrict (LinearMap.range Q.toLinearMap)).codRestrict
    (LinearMap.range (carry U Q).toLinearMap) hRange
  apply Module.Finite.of_surjective F
  rintro ⟨v, w, hw⟩
  refine ⟨⟨Q (U.symm w), ⟨U.symm w, rfl⟩⟩, Subtype.ext ?_⟩
  exact (carryApply U Q w).symm.trans hw

/-- Carry the original stock projection and each fixed excitation row,
while dilating the bank's amplitudes. -/
def bank (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (B : DialBank x r) : DialBank x r where
  f s k := dilate L (B.f s k)
  smooth s k := ⟨dilate_annular hL (B.smooth s k).1,
    species_scale (t := true) hL (B.smooth s k).2⟩
  distinct s k u l := by
    simp only [dilate_mate_amp, dilate_pair hL]
    exact B.distinct s k u l
  Q := carry (S.scaling L) B.Q
  finite := by
    let U := S.scaling L
    let := B.finite.2.2.1
    refine ⟨selfAdjoint_carry U B.finite.1, ?_, finite_range_carry U B.Q, ?_⟩
    · apply ContinuousLinearMap.ext
      intro v
      change carry U B.Q (carry U B.Q v) = carry U B.Q v
      rw [← carryMul, B.finite.2.1]
    · intro v
      rw [carryApply]
      exact finitePacket_scaling S hF hL (B.finite.2.2.2 (U.symm v))
  V s k := carry (S.scaling L) (B.V s k)
  one s k v := by
    rw [carryApply, carryApply]
    exact excite_scaling S hF hL (B.one s k ((S.scaling L).symm v))
  orthogonal s k u l := by
    let U := S.scaling L
    apply ContinuousLinearMap.ext
    intro v
    change (carry U (B.V s k)).adjoint (carry U (B.V u l) v) = _
    rw [← carryAdj, ← carryMul, B.orthogonal]
    split_ifs
    · rfl
    · simp only [carryApply, zero_apply, map_zero]
  reverse s k u l v := by
    let U := S.scaling L
    rw [carryApply U (B.V u l), ← mate_commute S hF hL, adjoint_carry_at,
      B.reverse, map_zero]

theorem bank_f (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (B : DialBank x r) (s : Preset) (k : Frequency r) :
    (bank S hF hL B).f s k = dilate L (B.f s k) := rfl

theorem bank_Q (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (B : DialBank x r) : (bank S hF hL B).Q = carry (S.scaling L) B.Q := rfl

theorem bank_V (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (B : DialBank x r) (s : Preset) (k : Frequency r) :
    (bank S hF hL B).V s k = carry (S.scaling L) (B.V s k) := rfl

/-- Carrying the dial preserves its self-adjoint and symmetry conditions
and its vanishing on the common orthogonal complement of the carried rows. -/
theorem conjugateRows_bank (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (B : DialBank x r) {d : Op x.H} (hd : conjugateRows B d) :
    conjugateRows (bank S hF hL B) (carry (S.scaling L) d) := by
  let U := S.scaling L
  have hm := mate_commute S hF hL
  refine ⟨selfAdjoint_carry U hd.1, commute_carry U d _ hm hd.2.1,
    commute_carry U d _ (sign_commute S hF hL) hd.2.2.1, ?_⟩
  intro u hu
  obtain ⟨v, rfl⟩ := U.surjective u
  rw [carryAt, hd.2.2.2 v ?_, map_zero]
  intro s k
  obtain ⟨hRow, hMate⟩ := hu s k
  rw [bank_V, adjoint_carry_at] at hRow
  rw [bank_V, ← hm v, adjoint_carry_at] at hMate
  exact ⟨U.injective (hRow.trans (U.map_zero).symm),
    U.injective (hMate.trans (U.map_zero).symm)⟩

end QG.Scalar.Measurements.Laboratory.ScaledBank
