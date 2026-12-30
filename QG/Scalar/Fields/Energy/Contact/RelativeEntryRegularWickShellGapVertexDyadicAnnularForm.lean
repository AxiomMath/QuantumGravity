import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum

/-! The translated pairing keeps one active-annulus half-count on each side. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private countOuterRow countMiddleTranslate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countSingleVector countSingleVector_norm_sq from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private wickVertexDyadic_clippedAnnulusMass from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRow
open private regularSector_mass_sum regularSector_mass_nonneg from
  QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier

/-- The occupied mass on a labelled sector, weighted by the exact active
number of legs in the annulus. -/
def wickVertexDyadic_annularSectorMass {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) (n : ℕ) (u : H.E) : ℝ :=
  ∫ x : Modes n, (relativeEntry_countBandNumber ann ha).value n x.1 *
    ‖S.wave n u x.1 x.2‖^2 ∂dm n

theorem wickVertexDyadic_annularSectorMass_nonneg {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) (n : ℕ) (u : H.E) :
    0 ≤ wickVertexDyadic_annularSectorMass S ha n u := by
  apply integral_nonneg
  intro x
  change 0 ≤ (∑ i : Fin n, if x.1 i ∈ ann then (1 : ℝ) else 0) * ‖S.wave n u x.1 x.2‖^2
  exact mul_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (sq_nonneg _)

/-- The total active-annulus mass sums all labelled sectors. -/
def wickVertexDyadic_annularMass {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) (u : H.E) : ℝ :=
  ∑' n, wickVertexDyadic_annularSectorMass S ha n u

theorem wickVertexDyadic_annularMass_summable_of_clip {H : Hilbert} (S : Sectors H)
    {hbar e D : ℝ} (hh : 0 ≤ hbar) (he : 0 < e) (hD : 0 ≤ D)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    (u : H.E) :
    let w := (S.fock hbar).energy.P (Iic D) u
    Summable (fun n => wickVertexDyadic_annularSectorMass S ha n w) ∧
      wickVertexDyadic_annularMass S ha w ≤ (D/e) * ‖w‖^2 := by
  intro w
  have hBound (n : ℕ) : wickVertexDyadic_annularSectorMass S ha n w ≤
      (D/e) * (sectorInner (S.wave n w) (S.wave n w)).re := by
    cases n with
    | zero =>
      have hZero : wickVertexDyadic_annularSectorMass S ha 0 w = 0 := by
        unfold wickVertexDyadic_annularSectorMass
        simp [relativeEntry_countBandNumber]
      rw [hZero]
      exact mul_nonneg (div_nonneg hD he.le) (regularSector_mass_nonneg (S.valid _ w))
    | succ n =>
      rw [Nat.add_comm n 1]
      exact wickVertexDyadic_clippedAnnulusMass S hh he ha hAnn n u
  have hm := regularSector_mass_sum S w
  have hs := Summable.of_nonneg_of_le (fun n => wickVertexDyadic_annularSectorMass_nonneg S ha n w)
    hBound (hm.summable.mul_left (D/e))
  refine ⟨hs, (hs.tsum_le_tsum hBound (hm.summable.mul_left (D/e))).trans_eq ?_⟩
  rw [tsum_mul_left, hm.tsum_eq]

/-- The translated annihilator Bessel estimate with the exact active
half-count mass. It applies on an arbitrary Fock vector without replacing
its active mass by a total-energy cutoff. -/
theorem wickVertexDyadic_annularRow {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) (n : ℕ) {f : Amp} (hf : Amplitude f)
    {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M)
    (hSupp : ∀ k ∉ ann, ∀ i, f k i = 0) (u : H.E) :
    (∫ b, ‖countOuterRow S n hf u b‖^2) ≤
      (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2) *
        wickVertexDyadic_annularSectorMass S ha (1+n) u := by
  let w := S.wave (1+n) u
  let F (p : Modes n × Space3) := ∑ i : Spins 1,
    regularRemovedFourier (fun k => conj (f k (i 0)) *
      ann.indicator (fun _ => raw w ((fun _ => k), i) p.1) k) p.2
  have h := wickVertexDyadic_translation_band (S.valid (1+n) u) ha hf hSup
  have hInt : Integrable (fun p => ‖F p‖^2) ((dm n).prod volume) :=
    h.1.integrable_norm_pow (by decide)
  have hA (b : Space3) : ‖countOuterRow S n hf u b‖^2 = ∫ x, ‖F (x,b)‖^2 ∂dm n := by
    change ‖countSingleVector S (relativeEntry_countContract_valid (S.valid (1+n) u)
      (relativeEntry_countProbe_memLp hf b))‖^2 = _
    rw [countSingleVector_norm_sq, ← sector_integral_sq
      (relativeEntry_countContract_valid (S.valid (1+n) u) (relativeEntry_countProbe_memLp hf b))]
    apply integral_congr_ae
    have hw := relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf b) u
    have hx := relativeEntry_countAnnihilation_translated S n hf u b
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
  rw [funext hA, ← integral_prod_symm _ hInt]
  exact h.2

/-- The occupation insertion costs its middle square-root cap. The two
outer annihilators retain the half-count weights of their own sectors. -/
theorem wickVertexDyadic_annularContact {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {ann : Set Space3} (ha : MeasurableSet ann)
    {b : ℕ} (T : Columns H (Occupation b)) (cap m : ℕ) (j : Fin b)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {Mf Mg : ℝ} (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ Mf)
    (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ Mg)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0)
    (u v : H.E) :
    let L := countOuterRow S (m+1) hf u
    let R := countOuterRow S m hg v
    let P := countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j F)
    ‖(∫ t, ⟪L t, P t (R t)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)‖ ≤
      (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg|) *
        (Real.sqrt (wickVertexDyadic_annularSectorMass S ha (1+(m+1)) u) *
          Real.sqrt (wickVertexDyadic_annularSectorMass S ha (1+m) v)) := by
  intro L R P
  have hForm := (relativeEntry_countPhysical_contact S hh T cap j F hF
    (m+1) m hf hg hMf hMg u v).2
  let C : ℝ := (Fintype.card (Spins 1) : ℝ) * (2 * Real.pi)^3
  have hC : 0 ≤ C := by unfold C; positivity
  let x := wickVertexDyadic_annularSectorMass S ha (1+(m+1)) u
  let y := wickVertexDyadic_annularSectorMass S ha (1+m) v
  have hRows (I M a : ℝ) (ha : 0 ≤ a) (h : I ≤ C * M^2 * a) :
      Real.sqrt I ≤ Real.sqrt C * |M| * Real.sqrt a := by
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hC (sq_nonneg _)), Real.sqrt_mul hC, Real.sqrt_sq_eq_abs]
  have hL := hRows _ Mf x (wickVertexDyadic_annularSectorMass_nonneg S ha _ u)
    ((wickVertexDyadic_annularRow S ha (m+1) hf hMf hfAnn u).trans_eq (by unfold C x; ring))
  have hR := hRows _ Mg y (wickVertexDyadic_annularSectorMass_nonneg S ha _ v)
    ((wickVertexDyadic_annularRow S ha m hg hMg hgAnn v).trans_eq (by unfold C y; ring))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2*Real.pi)^3)]
  calc
    _ ≤ (Real.sqrt ((cap : ℝ)+1) * (Real.sqrt C * |Mf| * Real.sqrt x) *
        (Real.sqrt C * |Mg| * Real.sqrt y)) / (2*Real.pi)^3 := by
      refine div_le_div_of_nonneg_right (hForm.trans ?_) (by positivity)
      gcongr
    _ = _ := by
      rw [show Real.sqrt ((cap : ℝ)+1) * (Real.sqrt C * |Mf| * Real.sqrt x) *
          (Real.sqrt C * |Mg| * Real.sqrt y) =
        (Real.sqrt C)^2 * (Real.sqrt ((cap : ℝ)+1) * |Mf| * |Mg|) *
          (Real.sqrt x * Real.sqrt y) by ring, Real.sq_sqrt hC]
      unfold C
      field_simp [Real.pi_ne_zero]
      rfl

/-- Summing the actual translated contact into the full Fock form still
retains the two active half-count masses. In particular the latter are
finite on the energy clips used to build each literal shell. -/
theorem wickVertexDyadic_annularContact_allSectors {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {ann : Set Space3} (ha : MeasurableSet ann)
    {b : ℕ} (T : Columns H (Occupation b)) (cap : ℕ) (j : Fin b)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {Mf Mg : ℝ} (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ Mf)
    (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ Mg)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0)
    (u v : H.E)
    (hu : Summable (fun n => wickVertexDyadic_annularSectorMass S ha n u))
    (hv : Summable (fun n => wickVertexDyadic_annularSectorMass S ha n v)) :
    let L (m : ℕ) := countOuterRow S (m+1) hf u
    let R (m : ℕ) := countOuterRow S m hg v
    let P := countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j F)
    let z (m : ℕ) := (∫ t, ⟪L m t, P t (R m t)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)
    Summable (fun m => ‖z m‖) ∧ ‖∑' m, z m‖ ≤
      (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg|) *
        (Real.sqrt (wickVertexDyadic_annularMass S ha u) *
          Real.sqrt (wickVertexDyadic_annularMass S ha v)) := by
  intro L R P z
  let A (n : ℕ) := wickVertexDyadic_annularSectorMass S ha n u
  let B (n : ℕ) := wickVertexDyadic_annularSectorMass S ha n v
  let K := Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg|
  have hA (n : ℕ) : 0 ≤ A n := wickVertexDyadic_annularSectorMass_nonneg S ha n u
  have hB (n : ℕ) : 0 ≤ B n := wickVertexDyadic_annularSectorMass_nonneg S ha n v
  have hFin (s : Finset ℕ) : ∑ m ∈ s, ‖z m‖ ≤ K *
      (Real.sqrt (∑' n, A n) * Real.sqrt (∑' n, B n)) := by
    calc
      _ ≤ ∑ m ∈ s, K * (Real.sqrt (A (1+(m+1))) * Real.sqrt (B (1+m))) :=
        Finset.sum_le_sum (fun m _ => wickVertexDyadic_annularContact S hh ha T cap m j F hF
          hf hg hMf hMg hfAnn hgAnn u v)
      _ ≤ K * (Real.sqrt (∑ m ∈ s, A (1+(m+1))) * Real.sqrt (∑ m ∈ s, B (1+m))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le s (fun _ => hA _) (fun _ => hB _))
          (by unfold K; positivity)
      _ ≤ _ := by
        let a : ℕ ↪ ℕ := ⟨fun m => 1+(m+1), fun _ _ h => Nat.add_right_cancel (Nat.add_left_cancel h)⟩
        let b : ℕ ↪ ℕ := ⟨fun m => 1+m, fun _ _ h => Nat.add_left_cancel h⟩
        gcongr
        · change ∑ m ∈ s, A (a m) ≤ _
          rw [← Finset.sum_map]
          exact hu.sum_le_tsum _ (fun n _ => hA n)
        · change ∑ m ∈ s, B (b m) ≤ _
          rw [← Finset.sum_map]
          exact hv.sum_le_tsum _ (fun n _ => hB n)
  have hs := summable_of_sum_le (fun n => norm_nonneg (z n)) hFin
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hFin)⟩

end QG.Scalar.Fields
