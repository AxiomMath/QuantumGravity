import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRow
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier

/-! Summation of the energy-clipped physical contact over all sectors. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private regularSector_mass_sum regularSector_mass_nonneg
  from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem wickVertexDyadic_finset_sectorMass {H : Hilbert} (S : Sectors H)
    (w : H.E) {f : ℕ → ℕ} (hf : Function.Injective f) (s : Finset ℕ) :
    (∑ i ∈ s, (sectorInner (S.wave (f i) w) (S.wave (f i) w)).re) ≤ ‖w‖^2 := by
  let k : ℕ ↪ ℕ := ⟨f, hf⟩
  have hh := regularSector_mass_sum S w
  calc
    _ = ∑ i ∈ s.map k, (sectorInner (S.wave i w) (S.wave i w)).re :=
      (Finset.sum_map s k _).symm
    _ ≤ _ := by
      rw [← hh.tsum_eq]
      exact hh.summable.sum_le_tsum _ (fun i _ => regularSector_mass_nonneg (S.valid i w))

/-- Adjacent-sector matrix elements with a uniform sector-mass bound sum
absolutely on the full original Fock space. The bound retains the same
constant and uses the native norm on each input. -/
theorem wickVertexDyadic_sectorSum {H : Hilbert} (S : Sectors H)
    (u v : H.E) (z : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ m, ‖z m‖ ≤ C *
      Real.sqrt (sectorInner (S.wave (1+(m+1)) u) (S.wave (1+(m+1)) u)).re *
      Real.sqrt (sectorInner (S.wave (1+m) v) (S.wave (1+m) v)).re) :
    Summable (fun m => ‖z m‖) ∧ ‖∑' m, z m‖ ≤ C * ‖u‖ * ‖v‖ := by
  let a (m : ℕ) := (sectorInner (S.wave (1+(m+1)) u) (S.wave (1+(m+1)) u)).re
  let b (m : ℕ) := (sectorInner (S.wave (1+m) v) (S.wave (1+m) v)).re
  have ha (m : ℕ) : 0 ≤ a m := regularSector_mass_nonneg (S.valid _ u)
  have hb (m : ℕ) : 0 ≤ b m := regularSector_mass_nonneg (S.valid _ v)
  have hFinite (s : Finset ℕ) : (∑ m ∈ s, ‖z m‖) ≤ C * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ∑ m ∈ s, C * (Real.sqrt (a m) * Real.sqrt (b m)) := by
        exact Finset.sum_le_sum fun m _ => (hB m).trans_eq (mul_assoc _ _ _)
      _ ≤ C * (Real.sqrt (∑ m ∈ s, a m) * Real.sqrt (∑ m ∈ s, b m)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le s ha hb) hC
      _ ≤ _ := by
        have hU : (∑ m ∈ s, a m) ≤ ‖u‖^2 := wickVertexDyadic_finset_sectorMass S u
          (f := fun m => 1+(m+1)) (fun _ _ h => Nat.add_right_cancel (Nat.add_left_cancel h)) s
        have hV : (∑ m ∈ s, b m) ≤ ‖v‖^2 := wickVertexDyadic_finset_sectorMass S v
          (f := fun m => 1+m) (fun _ _ h => Nat.add_left_cancel h) s
        have hX := Real.sqrt_le_sqrt hU
        have hY := Real.sqrt_le_sqrt hV
        rw [Real.sqrt_sq (norm_nonneg _)] at hX hY
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hX hY (Real.sqrt_nonneg _) (norm_nonneg _)) hC
  have hs := summable_of_sum_le (fun m => norm_nonneg (z m)) hFinite
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hFinite)⟩

/-- The normalized count-inserted translation pairing, summed over the
original Fock sectors after clipping both energies. All inactive spectators
are included. The price involves only one factor of the active count bound. -/
theorem wickVertexDyadic_energyForm_allSectors {H : Hilbert} (S : Sectors H)
    {hbar e d : ℝ} (hh : 0 < hbar) (he : 0 < e) (hd : 0 ≤ d)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    {b : ℕ} (T : Columns H (Occupation b)) (cap : ℕ) (j : Fin b)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {Mf Mg : ℝ} (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ Mf)
    (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ Mg)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0)
    (u v : H.E) :
    let Q := (S.fock hbar).energy.P (Iic d)
    let L (m : ℕ) := countOuterRow S (m+1) hf (Q u)
    let R (m : ℕ) := countOuterRow S m hg (Q v)
    let P := countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j F)
    let z (m : ℕ) := (∫ t, ⟪L m t, P t (R m t)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)
    Summable (fun m => ‖z m‖) ∧
      ‖∑' m, z m‖ ≤
        (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg| * (d/e)) *
          ‖Q u‖ * ‖Q v‖ := by
  intro Q L R P z
  let C (M : ℝ) := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2) * (d/e)
  have hRoot (M : ℝ) : Real.sqrt (C M) =
      Real.sqrt ((Fintype.card (Spins 1) : ℝ) * (2 * Real.pi)^3 * (d/e)) * |M| := by
    unfold C
    rw [show (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2) * (d/e) =
      ((Fintype.card (Spins 1) : ℝ) * (2 * Real.pi)^3 * (d/e)) * M^2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  have hC : (2 * Real.pi)^3 ≠ 0 := by positivity
  have hSimplify : ((2 * Real.pi)^3)⁻¹ *
      (Real.sqrt ((cap : ℝ)+1) * Real.sqrt (C Mf) * Real.sqrt (C Mg)) =
        Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg| * (d/e) := by
    rw [hRoot, hRoot]
    let V : ℝ := (Fintype.card (Spins 1) : ℝ) * (2 * Real.pi)^3 * (d/e)
    have hV : 0 ≤ V := by unfold V; positivity
    calc
      _ = ((2 * Real.pi)^3)⁻¹ *
          (Real.sqrt ((cap : ℝ)+1) * (Real.sqrt V)^2 * |Mf| * |Mg|) := by unfold V; ring
      _ = _ := by
        rw [Real.sq_sqrt hV]
        unfold V
        field_simp [hC, he.ne']
  apply wickVertexDyadic_sectorSum S (Q u) (Q v) z (by positivity)
  intro m
  have hForm := wickVertexDyadic_energyForm S hh he hd ha hAnn T cap m j F hF
    hf hg hMf hMg hfAnn hgAnn u v
  change ‖z m‖ ≤ _ at hForm
  rw [← hSimplify]
  exact hForm

end QG.Scalar.Fields
