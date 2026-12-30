import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnulus
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-! Energy-clipped annihilator rows with unrestricted spectator occupation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private wickVertexDyadicBandMass wickVertexDyadicBandMass_integrable
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnulus
open private countOuterRow countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countSingleVector countSingleVector_norm_sq
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

private theorem wickVertexDyadic_clippedAnnulusMass {H : Hilbert} (S : Sectors H)
    {hbar e d : ℝ} (hh : 0 ≤ hbar) (he : 0 < e)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    (n : ℕ) (v : H.E) :
    let w := (S.fock hbar).energy.P (Iic d) v
    let u := S.wave (1+n) w
    (∫ x : Modes (1+n), (relativeEntry_countBandNumber ann ha).value (1+n) x.1 *
      ‖u x.1 x.2‖^2 ∂dm (1+n)) ≤ (d/e) * (sectorInner u u).re := by
  intro w u
  let B := relativeEntry_countBandNumber ann ha
  have hi : Integrable (fun x : Modes (1+n) => B.value (1+n) x.1 * ‖u x.1 x.2‖^2)
      (dm (1+n)) := by
    have hiSum := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      wickVertexDyadicBandMass_integrable ha (S.valid (1+n) w) i
    exact hiSum.congr (ae_of_all _ fun x => by
      change (∑ i, wickVertexDyadicBandMass ann u i x) =
        (∑ i : Fin (1+n), if x.1 i ∈ ann then (1 : ℝ) else 0) * ‖u x.1 x.2‖^2
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x.1 i ∈ ann <;> simp [wickVertexDyadicBandMass, hi])
  rw [← sector_integral_sq (S.valid (1+n) w), ← integral_const_mul]
  refine integral_mono_ae hi (((sector_memLp (S.valid (1+n) w)).integrable_norm_pow
    (by decide : (2 : ℕ) ≠ 0)).const_mul (d/e)) ?_
  have hQ := (ShellObservable.charge hbar).spectral_event S
    (Prod.fst ⁻¹' Iic d) (measurable_fst measurableSet_Iic) (1+n) v
  have hp := Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Shell (1+n)))) (ν := (Measure.count : Measure (Spins (1+n))))
  filter_upwards [hp.ae hQ] with x hx
  by_cases hE : (freeTotal hbar x.1).1 ≤ d
  · have hB := relativeEntry_countBand_energy hh ha hAnn x.1
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (le_div_iff₀ he).2 (by nlinarith [hB.trans hE])
  · have hZero : u x.1 x.2 = 0 := by
      change S.wave (1+n) w x.1 = if (freeTotal hbar x.1).1 ≤ d then S.wave (1+n) v x.1 else 0 at hx
      exact congrFun (hx.trans (ite_eq_right hE)) x.2
    change B.value (1+n) x.1 * ‖u x.1 x.2‖^2 ≤ (d/e) * ‖u x.1 x.2‖^2
    simp [hZero]

/-- On the physical energy window, the translated annihilator has a
square-integral bound with (d/e) in place of the full occupation.
The constant is uniform in the number and momenta of inactive spectators. -/
theorem wickVertexDyadic_energyRow {H : Hilbert} (S : Sectors H)
    {hbar e d : ℝ} (hh : 0 < hbar) (he : 0 < e)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    (n : ℕ) {f : Amp} (hf : Amplitude f) {M : ℝ}
    (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M)
    (hSupp : ∀ k ∉ ann, ∀ i, f k i = 0) (v : H.E) :
    let w := (S.fock hbar).energy.P (Iic d) v
    let A := countOuterRow S n hf w
    MemLp A 2 (volume : Measure Space3) ∧
      (∫ b, ‖A b‖^2) ≤ (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2) *
        ((d/e) * (sectorInner (S.wave (1+n) w) (S.wave (1+n) w)).re) := by
  intro w A
  let u := S.wave (1+n) w
  let F (p : Modes n × Space3) := ∑ i : Spins 1,
    regularRemovedFourier (fun k => conj (f k (i 0)) *
      ann.indicator (fun _ => raw u ((fun _ => k), i) p.1) k) p.2
  have h := wickVertexDyadic_translation_band (S.valid (1+n) w) ha hf hSup
  have hInt : Integrable (fun p => ‖F p‖^2) ((dm n).prod volume) :=
    h.1.integrable_norm_pow (by decide)
  have hA (b : Space3) : ‖A b‖^2 = ∫ x, ‖F (x,b)‖^2 ∂dm n := by
    change ‖countSingleVector S (relativeEntry_countContract_valid (S.valid (1+n) w)
      (relativeEntry_countProbe_memLp hf b))‖^2 = _
    rw [countSingleVector_norm_sq, ← sector_integral_sq
      (relativeEntry_countContract_valid (S.valid (1+n) w) (relativeEntry_countProbe_memLp hf b))]
    apply integral_congr_ae
    have hw := relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf b) w
    have hx := relativeEntry_countAnnihilation_translated S n hf w b
    have hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := (Measure.count : Measure (Spins n)))
    filter_upwards [hp.ae hw, hp.ae hx] with x hw' hx'
    rw [← congrFun hw' x.2, hx' x.2]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext k
    by_cases hk : k ∈ ann
    · rw [indicator_of_mem hk]
    · simp [indicator_of_notMem hk, hSupp k hk]
  refine ⟨(relativeEntry_countPhysicalRow_sq S hh.ne' n hf hSup w).1, ?_⟩
  rw [funext hA, ← integral_prod_symm _ hInt]
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (wickVertexDyadic_clippedAnnulusMass S hh.le he ha hAnn n v) (by positivity))

/-- The count-inserted translation form on two energy-clipped inputs,
with the middle cap and the active-band price separated. There is no total
occupation factor. -/
theorem wickVertexDyadic_energyForm {H : Hilbert} (S : Sectors H)
    {hbar e d : ℝ} (hh : 0 < hbar) (he : 0 < e) (hd : 0 ≤ d)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    {b : ℕ} (T : Columns H (Occupation b)) (cap m : ℕ) (j : Fin b)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {Mf Mg : ℝ} (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ Mf)
    (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ Mg)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0)
    (u v : H.E) :
    let Q := (S.fock hbar).energy.P (Iic d)
    let x := S.wave (1+(m+1)) (Q u)
    let y := S.wave (1+m) (Q v)
    let L := countOuterRow S (m+1) hf (Q u)
    let R := countOuterRow S m hg (Q v)
    let P := countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j F)
    let C (M : ℝ) := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2) * (d/e)
    ‖(∫ t, ⟪L t, P t (R t)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)‖ ≤
      (((2 * Real.pi)^3)⁻¹ * (Real.sqrt ((cap : ℝ)+1) * Real.sqrt (C Mf) * Real.sqrt (C Mg))) *
        Real.sqrt (sectorInner x x).re * Real.sqrt (sectorInner y y).re := by
  intro Q x y L R P C
  have hForm := (relativeEntry_countPhysical_contact S hh.ne' T cap j F hF
    (m+1) m hf hg hMf hMg (Q u) (Q v)).2
  have hL := (wickVertexDyadic_energyRow S (d := d) hh he ha hAnn (m+1) hf hMf hfAnn u).2
  have hR := (wickVertexDyadic_energyRow S (d := d) hh he ha hAnn m hg hMg hgAnn v).2
  have hLeft : (∫ t, ‖L t‖^2) ≤ C Mf * (sectorInner x x).re :=
    hL.trans_eq (by unfold C; ring)
  have hRight : (∫ t, ‖R t‖^2) ≤ C Mg * (sectorInner y y).re :=
    hR.trans_eq (by unfold C; ring)
  have hC (M : ℝ) : 0 ≤ C M := by
    unfold C
    positivity
  have hRows : Real.sqrt ((cap : ℝ)+1) * Real.sqrt (∫ t, ‖L t‖^2) *
      Real.sqrt (∫ t, ‖R t‖^2) ≤ Real.sqrt ((cap : ℝ)+1) *
        (Real.sqrt (C Mf) * Real.sqrt (sectorInner x x).re) *
        (Real.sqrt (C Mg) * Real.sqrt (sectorInner y y).re) := by
    rw [← Real.sqrt_mul (hC Mf), ← Real.sqrt_mul (hC Mg)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLeft) (Real.sqrt_nonneg _))
      (Real.sqrt_le_sqrt hRight) (Real.sqrt_nonneg _) (by positivity)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2*Real.pi)^3)]
  exact (div_le_div_of_nonneg_right (hForm.trans hRows) (by positivity)).trans_eq (by ring)

end QG.Scalar.Fields
