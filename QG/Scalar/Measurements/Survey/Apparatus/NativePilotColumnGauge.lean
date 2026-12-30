import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! Identify all literal number columns from matching quadrature ladders. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.Recognition QG.Boson QG.Witness QG.Canonical.InstalledSupply QG.Scalar.Records
open private faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private labIntertwined_zero_range from QG.Scalar.Laboratory.Controls.LabOpeningGauge

variable {H K Y : Hilbert} {ι : Type}

def pilotTensorColumns (J : Split K Y H) (b : HilbertBasis (ι → ℕ) ℂ K.E) :
    Columns H (ι → ℕ) where
  rem := Y
  V n :=
    { toLinearMap := (pairWith (swapLegs J) (b n)).toLinearMap
      norm_map' := fun z => by
        change ‖J.pair (b n) z‖ = ‖z‖
        rw [pairNorm, b.orthonormal.1, one_mul] }
  orthogonal := by
    intro n m hnm v z
    change ⟪J.pair (b n) v, J.pair (b m) z⟫_ℂ = 0
    rw [J.inner, b.orthonormal.2 hnm, zero_mul]
  total := by
    have hb : Total b := (totalSpan _).mpr
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    have hY : Total (id : Y.E → Y.E) := (totalSpan _).mpr (by simp)
    have h := (totalSpan _).mp (faceSwap_pairTotal J hb hY)
    refine h.mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨n, v⟩, rfl⟩
    exact mem_iUnion.mpr ⟨n, ⟨v, rfl⟩⟩

variable {c : Constants} {x : Realized c} {w : Field x} [Fintype ι]

private theorem pilotColumns_unitary_of_matched_ladders
    (P T : Columns x.H (ι → ℕ)) (U : Unitary x.H x.H)
    {Q X Q' X' : ι → Spectrum x.H}
    (hP : ∀ i, ladderAt P (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (X i) i)
    (hT : ∀ i, ladderAt T U (Q i) (X i) i)
    (hP' : ∀ i, ladderAt P U.symm (Q' i) (X' i) i)
    (hT' : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (Q' i) (X' i) i) :
    ∃ I : Unitary T.rem P.rem, ∀ n v, U (T.V n v) = P.V n (I v) := by
  obtain ⟨R, hR⟩ := labColumns_intertwine_of_ladders P T U hP hT
  have hOnto : Function.Surjective R := by
    intro v
    obtain ⟨z, hz⟩ := labIntertwined_zero_range T P U.symm hT' hP' v
    refine ⟨z, (P.V 0).injective ?_⟩
    rw [← hR, hz, U.apply_symm_apply]
  exact ⟨LinearIsometryEquiv.ofSurjective R hOnto, hR⟩

/-- Transport the physically installed frame by its quadrature laws. One
onto idle isometry then identifies every number column. -/
theorem pilotColumns_of_stone (T : OscFrame w ι) (P : Columns x.H (ι → ℕ))
    (U : Unitary x.H x.H) (Q X : ι → Spectrum x.H)
    (hQ : ∀ i v, (Q i).law (U v) = (w.Φ (T.q i)).law v)
    (hX : ∀ i v, (X i).law (U v) = (w.Φ (T.p i)).law v)
    (hLadder : ∀ i, ladderAt P (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (X i) i) :
    ∃ I : Unitary T.rem P.rem, ∀ n v, U (T.V n v) = P.V n (I v) := by
  have hForward (i : ι) : ladderAt T.toColumns U (Q i) (X i) i := by
    intro n v
    exact ⟨(transferGraph (hQ i) freqMeas _ _).mp (T.numbers i n v).1,
      (transferGraph (hX i) freqMeas _ _).mp (T.numbers i n v).2⟩
  have hBackward (i : ι) : ladderAt P U.symm
      (w.Φ (T.q i)) (w.Φ (T.p i)) i := by
    intro n v
    constructor
    · apply (transferGraph (hQ i) freqMeas _ _).mpr
      rw [U.apply_symm_apply, U.apply_symm_apply]
      exact (hLadder i n v).1
    · apply (transferGraph (hX i) freqMeas _ _).mpr
      rw [U.apply_symm_apply, U.apply_symm_apply]
      exact (hLadder i n v).2
  exact pilotColumns_unitary_of_matched_ladders P T.toColumns U hLadder
    hForward hBackward T.numbers

end QG.Scalar.Laboratory.NativePilotAdmission
