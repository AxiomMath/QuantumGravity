import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCharges
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSeparation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitMovingChance

/-! Energy and momentum reads on an ordered shell of the occupied release. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.OccupiedShellCharges

open MovingFillingFamilies (ActiveCell Family RowCell rowCell)
open MovingPhysicalSupport (Momenta SpinString Support)
open private shellBase from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private filling_leg_le scale_ge_one from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitMovingChance

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {m first : ℕ}
  {N : RowCell m → ℕ} {F : Family p C τ m N} {a : ActiveCell m} {c : Constants}
  {e : MovingFieldGenerators.Ordered a.val} {edge R : ℝ}

private theorem filling_frequency_le_one (hs : Support F a c first (shellBase a c e) e)
    (hscale : 1 ≤ a.val.scale) (j : Fin e.2.2.1) : frequency c (e.2.2.2.1 j) ≤ 1 := by
  rcases e with ⟨⟨n, t, σ⟩, k, ⟨l, f, ρ⟩⟩
  obtain ⟨i, _, ⟨hl, hevent⟩, _, _⟩ := hs.digit
  have hrow := F.bands (rowCell a)
  have hbands : MovingFilling.Bands p a.val :=
    ⟨hrow.scale, hrow.fillingInterior, hrow.lowSecond, hrow.secondPrimary,
      hrow.primaryFilling, hrow.fillingHard⟩
  change l = MovingFilling.size a.val at hl
  change (hl ▸ f) ∈ _ at hevent
  subst l
  exact filling_leg_le hscale hbands (F.bin_spec a i).2.2 hevent j

/-- On the attached support the scalar charge above the edge reads the hard energy. -/
theorem sectorCharge_eq_hard_energy (hs : Support F a c first (shellBase a c e) e)
    (hr : OccupiedSeparation.Ready edge R) (hEdge : 1 ≤ edge)
    (hactive : active R a.val.dyad) :
    sectorCharge c 1 edge true _ (Momenta a e) (SpinString a e) = Body.energy c e.2.1 := by
  obtain ⟨_, _, hhardEdge, hindex⟩ := hr a.val hactive a.property.2
  have hscale : 1 ≤ a.val.scale := scale_ge_one (by omega)
  have hcap : a.val.scale ^ (-3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  have htravel (i : Fin e.1.1) : ¬ edge < frequency c (e.1.2.1 i) :=
    not_lt_of_ge ((hs.enlarged.2.2.2.2.2.2 i).1.2.trans (hcap.trans hEdge))
  have hhard (i : Fin a.val.hardCount) : edge < frequency c (e.2.1 i) :=
    lt_trans hhardEdge (hs.hardBands i).1.1
  have hfilling (i : Fin e.2.2.1) : ¬ edge < frequency c (e.2.2.2.1 i) :=
    not_lt_of_ge ((filling_frequency_le_one hs hscale i).trans hEdge)
  simp [sectorCharge, Body.energy, Fin.sum_univ_add, htravel, hhard, hfilling]

/-- The momentum cut removes the travelling block and keeps the two other blocks. -/
theorem remaining_eq_hard_add_filling (hs : Support F a c first (shellBase a c e) e)
    (hr : OccupiedSeparation.Ready edge R) (hactive : active R a.val.dyad) :
    OccupiedCharges.remaining c R (Momenta a e) =
      Body.momentum c e.2.1 + Body.momentum c e.2.2.2.1 := by
  obtain ⟨hplateau, hlow, _, _⟩ := hr a.val hactive a.property.2
  have htravel (i : Fin e.1.1) : outerBand R (frequency c (e.1.2.1 i)) :=
    hplateau _ (hs.enlarged.2.2.2.2.2.2 i).2
  have hhard (i : Fin a.val.hardCount) : ¬ outerBand R (frequency c (e.2.1 i)) :=
    fun hi => (hs.hardBands i).2 (hlow _ hi)
  have hfilling (i : Fin e.2.2.1) : ¬ outerBand R (frequency c (e.2.2.2.1 i)) :=
    fun hi => hs.fillingBand i (Or.inl (hlow _ hi))
  simp [OccupiedCharges.remaining, Body.momentum, Fin.sum_univ_add, Finset.smul_sum,
    htravel, hhard, hfilling]

end QG.Scalar.Binding.OccupiedShellCharges
