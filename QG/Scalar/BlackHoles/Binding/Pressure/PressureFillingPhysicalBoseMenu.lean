import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorPhysicalPrefilter
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairCompression
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBinNeutral

/-! The original physical Fock menu for the rounded one-date Bose alphabet. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Laboratory
open scoped Classical InnerProductSpace Matrix.Norms.Elementwise

namespace QG.Scalar.Binding.PressureFillingPhysicalBoseMenu

open QG.Canonical.BodyPlacement (Supported)
open PressureFillingBinMenu (MenuIndex balancedOccupation mergeOccupation_apply RadialProfile
  menuVector orthonormal_menuVector menuSum_supported menuVector_trace_bounds)
open PressureFillingDisjointBands (FrequencySupported)
open PressureFillingBinNeutral (filtered_menuSum_supported filtered_bin_menu_polynomial)
open PressureFillingNeutralFilter (filtered momentumRead)
open PressureFillingPhysicalBalanced (motionCompression)
open PressureFillingBankCompression (bankDiagonal)
open PressureFillingNeutralSpectral (rotation translation rotationTrace)
open PressureFillingPairedPolar (pairHilbert side)
open PressureFillingPairAmplitude (bankVec screened_lift bankAmplitude bankAmplitude_valid
  bankAmplitude_pair bankAmplitude_mate bankAmplitude_wave bankAmplitude_band)
open PressureFillingOneParticle (screened embed)
open private bankIndex from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorPhysicalPrefilter

variable {density : ℝ} {z g : ℝ → ℝ} {lower upper entropy ξ K A : ℝ}

/-- A local choice has exactly the rounded population of the bin in one sign. -/
abbrev LocalChoice (D : OneDateFillingBinDesign density z g lower upper entropy)
    (ξ K : ℝ) (i : Fin D.size) :=
  {f : Fin (oneDatePrefilterModeCount D ξ K i) → ℕ //
    ∑ j, f j = oneDatePrefilterPopulation D ξ K i}

instance localChoiceFintype (D : OneDateFillingBinDesign density z g lower upper entropy)
    (ξ K : ℝ) (i : Fin D.size) : Fintype (LocalChoice D ξ K i) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype _ _)

/-- The exact alphabet separates into independent choices in each bin and sign. -/
def occupationEquiv (D : OneDateFillingBinDesign density z g lower upper entropy) (ξ K : ℝ) :
    MenuIndex (LocalChoice D ξ K) ≃ ↥(oneDatePrefilterOccupations D ξ K) := by
  let toLabel (p : MenuIndex (LocalChoice D ξ K)) (j : OneDatePrefilterLabel D ξ K) : ℕ :=
    if j.1.2 = 0 then (p.1 j.1.1).1 j.2 else (p.2 j.1.1).1 j.2
  have hMem (p : MenuIndex (LocalChoice D ξ K)) :
      toLabel p ∈ oneDatePrefilterOccupations D ξ K := by
    apply mem_groupedFillingOccupations.mpr
    rintro ⟨i, s⟩
    fin_cases s
    · simpa [toLabel] using (p.1 i).2
    · simpa [toLabel] using (p.2 i).2
  let localize (p : ↥(oneDatePrefilterOccupations D ξ K)) (s : Fin 2) (i : Fin D.size) :
      LocalChoice D ξ K i :=
    ⟨fun j => p.1 ⟨(i, s), j⟩, mem_groupedFillingOccupations.mp p.2 (i, s)⟩
  refine ⟨fun p => ⟨toLabel p, hMem p⟩, fun p => (localize p 0, localize p 1), ?_, ?_⟩
  · intro p
    apply Prod.ext <;> funext i <;> apply Subtype.ext <;> funext j <;> simp [localize, toLabel]
  · intro p
    apply Subtype.ext
    funext ⟨⟨i, s⟩, j⟩
    fin_cases s <;> simp [toLabel, localize]

instance localChoiceNonempty (D : OneDateFillingBinDesign density z g lower upper entropy)
    (ξ K : ℝ) (i : Fin D.size) : Nonempty (LocalChoice D ξ K i) := by
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (oneDate_prefilter_occupations_card_pos D ξ K)
  exact ⟨((occupationEquiv D ξ K).symm ⟨f, hf⟩).1 i⟩

variable (D : OneDateFillingBinDesign density z g lower upper entropy)

/-- Extend a rounded choice by zero on the unused coordinates of the attained bank. -/
def localOccupation (r : Fin D.size → ℕ) (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ r i)
    (i : Fin D.size) (p : LocalChoice D ξ K i) : Fin (r i) →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm p.1).embDomain (Fin.castLEEmb (hFloor i))

theorem localOccupation_injective (r : Fin D.size → ℕ)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ r i) (i : Fin D.size) :
    Function.Injective (localOccupation D r hFloor i) :=
  (Finsupp.embDomain_injective _).comp (Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective)

theorem localOccupation_population (r : Fin D.size → ℕ)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ r i) (i : Fin D.size) (p : LocalChoice D ξ K i) :
    (localOccupation D r hFloor i p).sum (fun _ n => n) = oneDatePrefilterPopulation D ξ K i := by
  rw [localOccupation, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact p.2

/-- On both signs, the merged Fock label has exactly the corresponding multiplicity in the
rounded alphabet. -/
theorem balancedOccupation_retained (r : Fin D.size → ℕ)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ r i)
    (p : MenuIndex (LocalChoice D ξ K)) (i : Fin D.size) (s : Fin 2)
    (j : Fin (oneDatePrefilterModeCount D ξ K i)) :
    balancedOccupation (localOccupation D r hFloor) p
      (if s = 0 then Sum.inl ⟨i, Fin.castLE (hFloor i) j⟩
        else Sum.inr ⟨i, Fin.castLE (hFloor i) j⟩) =
      (occupationEquiv D ξ K p).1 ⟨(i, s), j⟩ := by
  have hCast (u : LocalChoice D ξ K i) :
      localOccupation D r hFloor i u (Fin.castLE (hFloor i) j) = u.1 j :=
    Finsupp.embDomain_apply_self (Fin.castLEEmb (hFloor i)) _ j
  fin_cases s <;>
    simp [balancedOccupation, mergeOccupation_apply, occupationEquiv, hCast]

/-- All coordinates outside the rounded initial segments have zero occupation. -/
theorem balancedOccupation_unused (r : Fin D.size → ℕ)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ r i)
    (p : MenuIndex (LocalChoice D ξ K)) (i : Fin D.size) (s : Fin 2)
    (j : Fin (r i)) (hj : oneDatePrefilterModeCount D ξ K i ≤ j.val) :
    balancedOccupation (localOccupation D r hFloor) p (if s = 0 then Sum.inl ⟨i, j⟩ else Sum.inr ⟨i, j⟩) = 0 := by
  have hj' : j ∉ Set.range (Fin.castLEEmb (hFloor i)) := by
    rintro ⟨k, rfl⟩
    exact (not_le_of_gt k.isLt) hj
  fin_cases s <;>
    simp [balancedOccupation, mergeOccupation_apply, localOccupation, Finsupp.embDomain_of_notMem_range _ _ _ hj']

/-- The homogeneous Fock degree of every merged column is bounded by the
fixed coefficient associated with the rounded physical design. -/
theorem rounded_degree_le (hξ : ξ ≤ 1) (hdensity : 0 ≤ density) (hK : 0 ≤ K)
    (hz : ∀ i, 0 ≤ z (D.tag i)) :
    (2 * (∑ i, oneDatePrefilterPopulation D ξ K i : ℕ) : ℝ) ≤
      (∑ i, 2 * (oneDatePrefilterDensity D ξ i * z (D.tag i))) * K ^ 3 := by
  simpa only [Nat.cast_sum, Finset.mul_sum] using oneDate_prefilter_degree_le D hξ hdensity hK hz

section Banks

variable {c : Constants} {x : Realized c} {b : ℝ} {hA : 0 < A}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
  {τ ρ M : Fin D.size → ℝ} {C : Fin D.size → ℕ → ℝ}
variable (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (C i) hA)

private theorem chart_pos (c : Constants) {A : ℝ} (hA : 0 < A) : 0 < A * c.length :=
  mul_pos hA (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))

private theorem exists_bankLift (i : Fin D.size) :
    ∃ S : (pairHilbert (B i).H).E →ₗᵢ[ℂ] screened,
      ∀ u, embed x (chart_pos c hA) (S u) = (B i).install u :=
  screened_lift x (chart_pos c hA) (B i).install fun u =>
    let ⟨p, hp⟩ := (B i).screened u
    ⟨p, hp.symm⟩

private def bankLift (i : Fin D.size) : (pairHilbert (B i).H).E →ₗᵢ[ℂ] screened :=
  Classical.choose (exists_bankLift B i)

private theorem bankLift_eq (i : Fin D.size) (u : (pairHilbert (B i).H).E) :
    embed x (chart_pos c hA) (bankLift B i u) = (B i).install u :=
  Classical.choose_spec (exists_bankLift B i) u

/-- The mode type of the attained bank before zero-extension of the populations. -/
abbrev BankMode (i : Fin D.size) := Fin (Module.finrank ℂ (B i).H.E)

/-- The original momentum amplitudes obtained from the installed isometries. -/
def physicalAmplitude (i : Fin D.size) (j : BankMode B i ⊕ BankMode B i) : Amp :=
  @bankAmplitude (B i).H (B i).finite (A * c.length) (bankLift B i) j

theorem physicalAmplitude_valid (i : Fin D.size) (j : BankMode B i ⊕ BankMode B i) :
    Amplitude (physicalAmplitude B i j) :=
  @bankAmplitude_valid (B i).H (B i).finite _ (chart_pos c hA) (bankLift B i) j

theorem physicalAmplitude_pair (i : Fin D.size) (j k : BankMode B i ⊕ BankMode B i) :
    pairAmp (physicalAmplitude B i j) (physicalAmplitude B i k) = if j = k then 1 else 0 :=
  @bankAmplitude_pair (B i).H (B i).finite _ (chart_pos c hA) (bankLift B i) j k

theorem physicalAmplitude_mate (i : Fin D.size) (j : BankMode B i) :
    physicalAmplitude B i (Sum.inr j) =ᵐ[volume] realMate (physicalAmplitude B i (Sum.inl j)) := by
  let : FiniteDimensional ℂ (B i).H.E := (B i).finite
  exact bankAmplitude_mate x (chart_pos c hA) (B i).install (bankLift B i) (bankLift_eq B i) (B i).mate j

/-- The physical interval of each bin in the chart. -/
def radialBands (D : OneDateFillingBinDesign density z g lower upper entropy)
    (K A : ℝ) (i : Fin D.size) : Set ℝ :=
  Ioo (D.lo i * K / A) (D.hi i * K / A)

theorem radialBands_disjoint {D : OneDateFillingBinDesign density z g lower upper entropy}
    (hK : 0 < K) (hA : 0 < A) :
    Pairwise fun i j => Disjoint (radialBands D K A i) (radialBands D K A j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro f hi hj
  have hOrder {i₁ i₂ : Fin D.size} (h : i₁ < i₂) :
      D.hi i₁ * K / A ≤ D.lo i₂ * K / A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (D.ordered i₁ i₂ h) hK.le) hA.le
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hi.2.trans_le (hOrder h)).not_ge hj.1.le
  · exact (hj.2.trans_le (hOrder h)).not_ge hi.1.le

theorem physicalAmplitude_band (i : Fin D.size) (j : BankMode B i ⊕ BankMode B i) :
    FrequencySupported c (radialBands D K A i) (physicalAmplitude B i j) := by
  let : FiniteDimensional ℂ (B i).H.E := (B i).finite
  exact bankAmplitude_band x (chart_pos c hA) (B i).install (bankLift B i) (bankLift_eq B i) j
    _ _ ((B i).band (bankVec (B i).H j))

/-- On the rounded subset the amplitudes give the actual physical modes, including their
exact sector and spin-resolved wave coefficients. -/
theorem retained_mode_wave (F : OneDatePrefilterModes x D ξ K A)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E)
    (hModes : ∀ i s (j : Fin (oneDatePrefilterModeCount D ξ K i)),
      F.mode ⟨(i, s), j⟩ = (B i).column (s, Fin.castLE (hFloor i) j))
    (i : Fin D.size) (s : Fin 2) (j : Fin (oneDatePrefilterModeCount D ξ K i)) :
    (x.F.wave 1 (F.mode ⟨(i,s),j⟩) =ᵐ[volume]
      productSector (fun _ : Fin 1 => physicalAmplitude B i (bankIndex (s, Fin.castLE (hFloor i) j)))) ∧
      ∀ n, n ≠ 1 → x.F.wave n (F.mode ⟨(i,s),j⟩) =ᵐ[volume] 0 := by
  let : FiniteDimensional ℂ (B i).H.E := (B i).finite
  rw [hModes, OneDatePhysicalPairedBin.column]
  exact bankAmplitude_wave x (chart_pos c hA) (B i).install (bankLift B i) (bankLift_eq B i) _

/-- The Bose Fock columns on the original realized Hilbert space. -/
def physicalMenu (hK : 0 < K)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E) :
    MenuIndex (LocalChoice D ξ K) → x.H.E :=
  menuVector x (radialBands D K A) (radialBands_disjoint (hA := hA) hK)
    (physicalAmplitude B) (physicalAmplitude_valid B) (physicalAmplitude_pair B)
    (physicalAmplitude_band B) (localOccupation D _ hFloor)

theorem orthonormal_physicalMenu (hK : 0 < K)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E) :
    Orthonormal ℂ (physicalMenu B hK hFloor) :=
  orthonormal_menuVector x _ _ _ _ _ _ _ (localOccupation_injective D _ hFloor)

end Banks

section Endpoints

variable {c : Constants} {x : Realized c} {radius : Radius} {p : Body.Calibration radius}
variable {D : OneDateFillingBinDesign density z g lower 1 entropy}

/-- The calibrated count is the cardinality of the physical menu index. -/
theorem rounded_menu_count (F : OneDatePrefilterData x p D ξ A) :
    let K := oneDatePrefilterScale p A
    let size := Fintype.card (MenuIndex (LocalChoice D ξ K))
    0 < size ∧ (entropy / p.κ ^ 2) * A ^ 2 ≤ Real.log (size : ℝ) := by
  dsimp only
  rw [Fintype.card_congr (occupationEquiv D ξ _), Fintype.card_coe]
  exact ⟨F.count_pos, F.count⟩

/-- The exact unsigned shell counts imply both calibrated kinetic endpoints of the rounded
prefilling data. -/
theorem radialProfile_energy (F : OneDatePrefilterData x p D ξ A)
    {n : ℕ} {k : Shell n}
    (h : RadialProfile c (radialBands D (oneDatePrefilterScale p A) A)
      (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A)) n k) :
    Body.energy c k ∈ Icc (lower * (oneDatePrefilterScale p A) ^ 4 / A)
      ((oneDatePrefilterScale p A) ^ 4 / A) := by
  let K := oneDatePrefilterScale p A
  have hA : 0 < A := zero_lt_one.trans F.large
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hA p.price.1) _
  let I := radialBands D K A
  let bin (l : Fin n) : Fin D.size := Classical.choose (h.2.1 l)
  have hBin (l : Fin n) : frequency c (k l) ∈ I (bin l) := Classical.choose_spec (h.2.1 l)
  have hLabel (l : Fin n) (i : Fin D.size) : bin l = i ↔ frequency c (k l) ∈ I i := by
    refine ⟨fun e => e ▸ hBin l, fun hmem => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (radialBands_disjoint (D := D) hK hA hne) (hBin l) hmem
  have hCount (i : Fin D.size) :
      (Finset.univ.filter (fun l => bin l = i)).card = 2 * oneDatePrefilterPopulation D ξ K i := by
    have hi := h.2.2 i
    change Fintype.card {l : Fin n // frequency c (k l) ∈ I i} = _ at hi
    rw [Fintype.card_subtype] at hi
    rw [Finset.filter_congr fun l _ => hLabel l i]
    exact hi
  have hWeights (e : Fin D.size → ℝ) :
      (∑ l, e (bin l) * K / A) =
        (K / A) * ∑ i, 2 * e i * (oneDatePrefilterPopulation D ξ K i : ℝ) := by
    rw [← Finset.sum_fiberwise Finset.univ bin]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ _l ∈ Finset.univ with bin _l = i, e i * K / A := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [(Finset.mem_filter.mp hl).2]
      _ = _ := by
        rw [Finset.sum_const, hCount, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have hL := mul_le_mul_of_nonneg_left F.lower_endpoint (div_nonneg hK.le hA.le)
  have hU := mul_le_mul_of_nonneg_left F.upper_endpoint (div_nonneg hK.le hA.le)
  refine ⟨?_, ?_⟩
  · calc
      lower * K ^ 4 / A = (K / A) * (lower * K ^ 3) := by ring
      _ ≤ _ := hL
      _ = ∑ l, D.lo (bin l) * K / A := (hWeights D.lo).symm
      _ ≤ Body.energy c k := Finset.sum_le_sum fun l _ => (hBin l).1.le
  · calc
      Body.energy c k ≤ ∑ l, D.hi (bin l) * K / A := Finset.sum_le_sum fun l _ => (hBin l).2.le
      _ = _ := hWeights D.hi
      _ ≤ (K / A) * K ^ 3 := hU
      _ = K ^ 4 / A := by ring

/-- A vector with the rounded radial profile has both of the calibrated shell energy bounds. -/
theorem radialProfile_supported_energy (F : OneDatePrefilterData x p D ξ A) {v : x.H.E}
    (h : Supported x v (fun n k _ => RadialProfile c (radialBands D (oneDatePrefilterScale p A) A)
      (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A)) n k)) :
    Supported x v (fun n k _ => RadialProfile c (radialBands D (oneDatePrefilterScale p A) A)
      (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A)) n k ∧
      Body.energy c k ∈ Icc (lower * (oneDatePrefilterScale p A) ^ 4 / A)
        ((oneDatePrefilterScale p A) ^ 4 / A)) := by
  intro n
  filter_upwards [h n] with k hk σ hσ
  exact ⟨hk σ hσ, radialProfile_energy F (hk σ hσ)⟩

end Endpoints

section PhysicalBounds

variable {c : Constants} {x : Realized c} {b : ℝ} {hA : 0 < A}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
  {τ ρ M : Fin D.size → ℝ} {C : Fin D.size → ℕ → ℝ}
variable (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (C i) hA)

private theorem physical_compression_bounds (i : Fin D.size) (q : VacancySO3 × Space3)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hOff : ∀ u, ‖rotation x q.1 (translation x q.2 ((B i).install u)) - (B i).install u‖ ≤
      d * ‖(B i).install u‖)
    (hCross : ∀ u v, ‖⟪(B i).install (side (B i).H false u),
      rotation x q.1 (translation x q.2 ((B i).install (side (B i).H true v)))⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖) :
    let T := motionCompression c q (physicalAmplitude B i) (physicalAmplitude_valid B i)
      (physicalAmplitude_pair B i)
    ‖T - 1‖ ≤ d ∧ ‖T - bankDiagonal T‖ ≤ e := by
  let : FiniteDimensional ℂ (B i).H.E := (B i).finite
  have h := PressureFillingPairCompression.compression_bounds x (chart_pos c hA)
    (B i).install (bankLift B i) (bankLift_eq B i) q he hd (B i).mate hCross hOff
  exact ⟨h.1, h.2.2.1⟩

set_option maxHeartbeats 1000000 in
/-- In every bin the original motion compression has the common displacement
bound and inherits the rapid cross estimate of the same physical bank. -/
theorem physicalAmplitude_compression_rates (hK : 0 < K)
    (hM : ∀ i, 0 ≤ M i) (hC : ∀ i N, 0 ≤ C i N) (q : VacancySO3 × Space3) (i : Fin D.size) :
    let T := motionCompression c q (physicalAmplitude B i) (physicalAmplitude_valid B i)
      (physicalAmplitude_pair B i)
    ‖T - 1‖ ≤ 2 * ((∑ j, M j) * K ^ 4 * ‖q.1.val - (1 : Matrix Axis Axis ℝ)‖ +
      (∑ j, D.hi j) * K / A * ‖q.2‖) ∧ ‖T - bankDiagonal T‖ ≤ 1 ∧
      ∀ N : ℕ, (∀ j, ‖q.2‖ ≤ ρ j * A) → ‖T - bankDiagonal T‖ ≤ (∑ j, C j N) / K ^ N := by
  dsimp only
  let d := 2 * ((∑ i, M i) * K ^ 4 * ‖q.1.val - (1 : Matrix Axis Axis ℝ)‖ +
    (∑ i, D.hi i) * K / A * ‖q.2‖)
  have hHi (i : Fin D.size) : 0 ≤ D.hi i :=
    ((D.lo_pos i).trans ((D.tag_inside i).1.trans (D.tag_inside i).2)).le
  have hM₀ : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM i
  have hP : 0 ≤ ∑ i, D.hi i := Finset.sum_nonneg fun i _ => hHi i
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hOff (i : Fin D.size) (u : (pairHilbert (B i).H).E) :
      ‖rotation x q.1 (translation x q.2 ((B i).install u)) - (B i).install u‖ ≤
        d * ‖(B i).install u‖ := by
    refine ((B i).offset q.1 q.2 u).trans ?_
    dsimp [d]
    gcongr
    · exact Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)
    · exact Finset.single_le_sum (fun j _ => hHi j) (Finset.mem_univ i)
  have hTrivial (i : Fin D.size) (u v : (B i).H.E) :
      ‖⟪(B i).install (side (B i).H false u),
        rotation x q.1 (translation x q.2 ((B i).install (side (B i).H true v)))⟫_ℂ‖ ≤
          1 * ‖u‖ * ‖v‖ := by
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [(rotation x q.1).norm_map, (translation x q.2).norm_map,
      (B i).install.norm_map, (B i).install.norm_map, (side (B i).H false).norm_map,
      (side (B i).H true).norm_map, one_mul]
  have hBase := physical_compression_bounds B i q hd zero_le_one (hOff i) (hTrivial i)
  refine ⟨hBase.1, hBase.2, ?_⟩
  intro N hSmall
  let e := (∑ i, C i N) / K ^ N
  have he : 0 ≤ e := div_nonneg (Finset.sum_nonneg fun i _ => hC i N) (by positivity)
  have hRapid (i : Fin D.size) (u v : (B i).H.E) :
      ‖⟪(B i).install (side (B i).H false u),
        rotation x q.1 (translation x q.2 ((B i).install (side (B i).H true v)))⟫_ℂ‖ ≤
          e * ‖u‖ * ‖v‖ := by
    refine ((B i).cross N q.1 q.2 (hSmall i) u v).trans ?_
    dsimp [e]
    rw [← div_eq_mul_inv]
    gcongr
    exact Finset.single_le_sum (fun j _ => hC j N) (Finset.mem_univ i)
  exact (physical_compression_bounds B i q hd he (hOff i) (hRapid i)).2

set_option maxHeartbeats 1000000 in
/-- The actual physical columns supply displacement for every rotation and
translation, and rapid lower trace control in their common short-translation
range. The estimates use only the total rounded degree. -/
theorem physicalMenu_trace_bounds (hK : 0 < K)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E)
    (hM : ∀ i, 0 ≤ M i) (hC : ∀ i N, 0 ≤ C i N) (q : VacancySO3 × Space3) :
    let P := (∑ i, D.hi i)
    let M₀ := (∑ i, M i)
    let degree : ℕ := ∑ i, oneDatePrefilterPopulation D ξ K i
    let t := rotationTrace x (physicalMenu B hK hFloor) q
    |t - 1| ≤ (2 * (degree : ℝ)) *
      (2 * (M₀ * K ^ 4 * ‖q.1.val - (1 : Matrix Axis Axis ℝ)‖ + P * K / A * ‖q.2‖)) ∧
      (∀ N : ℕ, (∀ i, ‖q.2‖ ≤ ρ i * A) → -(2 * (degree : ℝ)) * ((∑ i, C i N) / K ^ N) ≤ t) := by
  dsimp only
  let d := 2 * ((∑ i, M i) * K ^ 4 * ‖q.1.val - (1 : Matrix Axis Axis ℝ)‖ +
    (∑ i, D.hi i) * K / A * ‖q.2‖)
  have hM₀ : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM i
  have hP : 0 ≤ ∑ i, D.hi i := Finset.sum_nonneg fun i _ =>
    ((D.lo_pos i).trans ((D.tag_inside i).1.trans (D.tag_inside i).2)).le
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hRates (i : Fin D.size) := physicalAmplitude_compression_rates B hK hM hC q i
  have hTrace {e : ℝ} (he : 0 ≤ e)
      (hCross : ∀ i,
        let T := motionCompression c q (physicalAmplitude B i) (physicalAmplitude_valid B i)
          (physicalAmplitude_pair B i)
        ‖T - bankDiagonal T‖ ≤ e) :=
    menuVector_trace_bounds x (radialBands D K A) (radialBands_disjoint (D := D) hK hA)
      (physicalAmplitude B) (physicalAmplitude_valid B) (physicalAmplitude_pair B)
      (physicalAmplitude_band B) (localOccupation D _ hFloor) q
      (oneDatePrefilterPopulation D ξ K) (localOccupation_population D _ hFloor)
      (physicalAmplitude_mate B) hd he (fun i => (hRates i).1) hCross
  refine ⟨(hTrace zero_le_one (fun i => (hRates i).2.1)).2, ?_⟩
  intro N hSmall
  have he : 0 ≤ (∑ i, C i N) / K ^ N :=
    div_nonneg (Finset.sum_nonneg fun i _ => hC i N) (by positivity)
  exact (hTrace he (fun i => (hRates i).2.2 N hSmall)).1


end PhysicalBounds

set_option maxHeartbeats 1300000 in
/-- For a physical bank family indexed by the filling scale, the common
neutral map has the polynomial norm and momentum budget on the same Bose
menu. The choice of the family below the eventual scale has no effect on
the bound. -/
theorem physicalMenu_filtered_polynomial {c : Constants} (x : Realized c)
    {b ξ : ℝ} (hb : 0 < b) (hξ : ξ ≤ 1)
    {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
    {τ ρ M : Fin D.size → ℝ} {C : Fin D.size → ℕ → ℝ}
    (hM : ∀ i, 0 ≤ M i) (hC : ∀ i N, 0 ≤ C i N) (hz : ∀ i, 0 ≤ z (D.tag i))
    (A K' : ℝ → ℝ) (hA : ∀ K, 0 < A K) (hK' : ∀ K, 0 < K' K)
    (hScale : ∀ᶠ K in atTop, K' K = K)
    (B : ∀ K i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ (K' K) (A K)
      (τ i) (ρ i) (M i) (C i) (hA K))
    (hFloor : ∀ K i, oneDatePrefilterModeCount D ξ (K' K) i ≤ Module.finrank ℂ (B K i).H.E)
    {r : ℝ} (hr : 0 < r) (hRadius : ∀ i, 2 * r ≤ ρ i) :
    ∃ L > 0, ∀ᶠ K in atTop,
      let v := physicalMenu (B K) (hK' K) (hFloor K)
      let D₀ := (Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) : ℝ)⁻¹ *
        ∑ j, ‖filtered x r (A K) (v j)‖ ^ 2
      let N := (Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) : ℝ)⁻¹ *
        ∑ j, ∑ i : Axis, ‖momentumRead x r (A K) i (v j)‖ ^ 2
      L / K ^ (75 : ℕ) ≤ D₀ ∧ N ≤ 648 * r⁻¹ ^ 2 * D₀ := by
  let M₀ := 2 * ∑ i, M i
  let P₀ := 2 * ∑ i, D.hi i
  let Q := ∑ i, 2 * (oneDatePrefilterDensity D ξ i * z (D.tag i))
  have hb₀ : 0 ≤ b ^ 3 / Real.pi := by positivity
  have hM₀ : 0 ≤ M₀ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hM i)
  have hP₀ : 0 ≤ P₀ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    ((D.lo_pos i).trans ((D.tag_inside i).1.trans (D.tag_inside i).2)).le)
  have hQ : 0 ≤ Q := by
    have h := rounded_degree_le D (K := 1) hξ hb₀ zero_le_one hz
    simp only [one_pow, mul_one] at h
    exact (by positivity : 0 ≤ (2 * (∑ i, oneDatePrefilterPopulation D ξ 1 i : ℕ) : ℝ)).trans h
  apply filtered_bin_menu_polynomial (κ := fun K i => BankMode (B K) i)
    (ι := fun K => LocalChoice D ξ (K' K)) x A (.of_forall hA)
    (fun K => radialBands D (K' K) (A K)) (fun K => radialBands_disjoint (D := D) (hK' K) (hA K))
    (fun K => physicalAmplitude (B K)) (fun K => physicalAmplitude_valid (B K))
    (fun K => physicalAmplitude_pair (B K)) (fun K => physicalAmplitude_band (B K))
    (fun K => localOccupation D _ (hFloor K))
    (.of_forall fun K => localOccupation_injective D _ (hFloor K))
    (fun K => oneDatePrefilterPopulation D ξ (K' K))
    (fun K => localOccupation_population D _ (hFloor K)) (.of_forall fun K => physicalAmplitude_mate (B K))
    hr hM₀ hP₀ hQ 3
  · exact hScale.mono fun K hk =>
      (rounded_degree_le D hξ hb₀ (hK' K).le hz).trans_eq (by rw [hk])
  · filter_upwards [hScale] with K hk
    intro q i
    exact (physicalAmplitude_compression_rates (B K) (hK' K) hM hC q i).1.trans_eq (by
      rw [hk]
      dsimp [M₀, P₀]
      ring)
  · intro N
    refine ⟨∑ i, C i N, Finset.sum_nonneg (fun i _ => hC i N), ?_⟩
    filter_upwards [hScale] with K hk
    intro q hq i
    have hSmall (j : Fin D.size) : ‖q.2‖ ≤ ρ j * A K := by
      calc
        ‖q.2‖ ≤ 2 * (A K * r) := hq.le
        _ = (2 * r) * A K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hRadius j) (hA K).le
    exact ((physicalAmplitude_compression_rates (B K) (hK' K) hM hC q i).2.2 N hSmall).trans_eq
      (by rw [hk])

section ShellSupport

variable {c : Constants} {x : Realized c} {b : ℝ} {hA : 0 < A}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
variable {τ ρ M : Fin D.size → ℝ} {C : Fin D.size → ℕ → ℝ}
variable (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (C i) hA)
variable (hK : 0 < K)
variable (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E)

/-- The exact radial profile of every superposition of the original Bose menu. -/
theorem physicalMenu_supported
    (s : Finset (MenuIndex (LocalChoice D ξ K))) (w : MenuIndex (LocalChoice D ξ K) → ℂ) :
    Supported x (∑ j ∈ s, w j • physicalMenu B hK hFloor j)
      (fun n k _ => RadialProfile c (radialBands D K A) (oneDatePrefilterPopulation D ξ K) n k) :=
  menuSum_supported x (radialBands D K A) (radialBands_disjoint (D := D) hK hA)
    (physicalAmplitude B) (physicalAmplitude_valid B) (physicalAmplitude_pair B)
    (physicalAmplitude_band B) (localOccupation D _ hFloor) (oneDatePrefilterPopulation D ξ K)
    (localOccupation_population D _ hFloor) s w

/-- The exact radial profile of every Bose superposition is preserved by
the original neutral map. -/
theorem filtered_physicalMenu_supported {r : ℝ} (hr : 0 < r)
    (s : Finset (MenuIndex (LocalChoice D ξ K))) (w : MenuIndex (LocalChoice D ξ K) → ℂ) :
    Supported x (filtered x r A (∑ j ∈ s, w j • physicalMenu B hK hFloor j))
      (fun n k _ => RadialProfile c (radialBands D K A) (oneDatePrefilterPopulation D ξ K) n k) :=
  filtered_menuSum_supported x hr A (radialBands D K A)
    (radialBands_disjoint (D := D) hK hA) (fun _ => measurableSet_Ioo)
    (physicalAmplitude B) (physicalAmplitude_valid B) (physicalAmplitude_pair B)
    (physicalAmplitude_band B) (localOccupation D _ hFloor) (oneDatePrefilterPopulation D ξ K)
    (localOccupation_population D _ hFloor) s w

end ShellSupport

/-- The attained design and calibrated count supply one coherent physical menu with a fixed
cubic degree bound, using the very same retained columns. -/
theorem oneDate_physical_bose_menu {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius) {b lower η ε : ℝ}
    (hb : 0 < b) (hlo : lower < 1) (hη : 0 < η) (hε : 0 < ε) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - η * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ τ ρ M : Fin D.size → ℝ, ∃ C : Fin D.size → ℕ → ℝ,
        (∀ i, 0 < τ i ∧ 0 < ρ i ∧ 0 ≤ M i ∧ ∀ N, 0 ≤ C i N) ∧
        ∃ Q ≥ 0, ∀ᶠ A : ℝ in atTop, ∃ F : OneDatePrefilterData x p D ξ A, ∃ hA : 0 < A,
          let K := oneDatePrefilterScale p A
          ∃ B : ∀ i : Fin D.size,
            OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (C i) hA,
          ∃ hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E,
          ∃ hK : 0 < K,
          (∀ i s (j : Fin (oneDatePrefilterModeCount D ξ K i)),
            F.modes.mode ⟨(i,s),j⟩ = (B i).column (s, Fin.castLE (hFloor i) j)) ∧
          Orthonormal ℂ (physicalMenu (D := D) (K := K) (A := A) (ξ := ξ) B hK hFloor) ∧
          (4 * Body.boseScale b / (3 * p.κ ^ 2) - η) * A ^ 2 ≤
            Real.log (Fintype.card (MenuIndex (LocalChoice D ξ K)) : ℝ) ∧
          (2 * (∑ i, oneDatePrefilterPopulation D ξ K i : ℕ) : ℝ) ≤ Q * K ^ 3 := by
  obtain ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, C, hPos, hData⟩ :=
    oneDate_equator_physical_prefilter_with_rates x p hb hlo hη hε
  have hβ₀ : 0 < Body.boseScale b := by unfold Body.boseScale; positivity
  have hz (i : Fin D.size) : 0 ≤ oneDateBosePopulation β (D.tag i) := by
    have he := Real.one_lt_exp_iff.mpr (mul_pos (hβ₀.trans hβ) ((D.lo_pos i).trans (D.tag_inside i).1))
    exact div_nonneg zero_le_one (sub_nonneg.mpr he.le)
  let Q := ∑ i, 2 * (oneDatePrefilterDensity D ξ i * oneDateBosePopulation β (D.tag i))
  have hQ : 0 ≤ Q := by
    have h := rounded_degree_le D (K := 1) hξ.2.le (by positivity) zero_le_one hz
    simp only [one_pow, mul_one] at h
    exact (by positivity : 0 ≤ (2 * (∑ i, oneDatePrefilterPopulation D ξ 1 i : ℕ) : ℝ)).trans h
  refine ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, C, hPos, Q, hQ, ?_⟩
  filter_upwards [hData] with A hDataA
  obtain ⟨F, hA, B, hFloor, hModes⟩ := hDataA
  let K := oneDatePrefilterScale p A
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hA p.price.1) _
  refine ⟨F, hA, B, hFloor, hK, hModes, orthonormal_physicalMenu B hK hFloor, ?_, ?_⟩
  · rw [Fintype.card_congr (occupationEquiv D ξ K), Fintype.card_coe]
    exact F.calibrated_count
  · exact rounded_degree_le D hξ.2.le (by positivity) hK.le hz

end QG.Scalar.Binding.PressureFillingPhysicalBoseMenu
