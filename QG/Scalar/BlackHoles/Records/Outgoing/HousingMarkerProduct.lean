import QG.Scalar.BlackHoles.Records.Outgoing.HousingMarkerSymmetrization
import QG.Scalar.BlackHoles.Records.Outgoing.HousingOccupationSupport
import QG.Scalar.BlackHoles.Records.Outgoing.HousingHardRowMargins
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-! Exact unshifted marker-row membership on the physical high/soft product. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.Driven
open ScalarModel.BH.Driven (bandwidth loan soft)
open QG.Scalar.Binding
open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private housing_marker_head housing_marker_tail housing_marker_order from QG.Scalar.BlackHoles.Records.Outgoing.HousingMarkerSymmetrization
open private housing_permute_marker housing_permute_marker_soft from QG.Scalar.BlackHoles.Records.Outgoing.HousingMarkerSymmetrization
open private sectionWave_smul from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

private theorem housing_tensorWave_body_occupation {v w : x.H.E} {a m N : ℕ} (h : a+m=N)
    (hnum : ∀ j, j ≠ a → x.F.wave j v =ᵐ[volume] 0) (F : Sector a)
    (hF : x.F.wave a v =ᵐ[volume] F) :
    ∀ᵐ k : Shell N ∂volume,
      tensorWave v w N k = fun σ => ((Real.sqrt (N.choose a) : ℂ) / N.factorial) *
        ∑ π : Equiv.Perm (Fin N),
          F (shellParts h π k).1 (σ ∘ π ∘ Fin.cast h ∘ Fin.castAdd m) *
          x.F.wave m w (shellParts h π k).2 (σ ∘ π ∘ Fin.cast h ∘ Fin.natAdd a) := by
  let j₀ : Fin (N+1) := ⟨a, by omega⟩
  have hp (j : Fin (N+1)) (π : Equiv.Perm (Fin N)) : ∀ᵐ k : Shell N ∂volume,
      j.val ≠ a → x.F.wave j.val v
        (shellParts (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) π k).1 = 0 := by
    let P := (shellParts_preserving (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) π).quasiMeasurePreserving
    by_cases hj : j.val = a
    · exact ae_of_all _ fun _ h => (h hj).elim
    · exact (P.ae (Measure.quasiMeasurePreserving_fst.ae (hnum j.val hj))).mono fun _ hz _ => hz
  have hmain (π : Equiv.Perm (Fin N)) : ∀ᵐ k : Shell N ∂volume,
      x.F.wave a v (shellParts h π k).1 = F (shellParts h π k).1 :=
    (shellParts_preserving h π).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hF)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hp j), ae_all_iff.mpr hmain] with k hk hmain
  funext σ
  unfold tensorWave
  rw [Finset.sum_eq_single j₀]
  · have he : N - a = m := by omega
    subst m
    change ((Real.sqrt (N.choose a) : ℂ) / N.factorial) * _ = _
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    change x.F.wave a v (shellParts h π k).1 _ * x.F.wave (N-a) w (shellParts h π k).2 _ = _
    rw [hmain π]
    rfl
  · intro j _ hne
    have hj : j.val ≠ a := fun he => hne (Fin.ext he)
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun π _ => ?_
    exact mul_eq_zero_of_left (congrFun (hk j π hj) _) _
  · simp

/-- The actual product is in the unshifted hard row once the appended tests
hold on each allowed occupation and all contributing marker terms. -/
private theorem housingFrequencySplit_mem_hardRow_and_rowSpan {R ζ : ℝ} {first j n : ℕ} (hj : first ≤ j)
    (u : (housingHighFock x R).E) (w : (housingSoftSpace x R ζ).E)
    (U : Set ℝ) (g : Space3 → Sector n)
    (hu₀ : ∀ l, l ≠ n+3 → x.F.wave l (u : x.H.E) =ᵐ[volume] 0)
    (hu : x.F.wave (n+3) (u : x.H.E) =ᵐ[volume]
      Body.sectionWave p x ((j:ℝ)^4) false true U g)
    (hrow : ∀ m ≤ 2 * ⌈loan ζ R⌉₊, ∀ᵐ k : Shell (n+m+3) ∂volume,
      ∀ (π : Equiv.Perm (Fin (n+m+3))) (σ : Spins (n+m+3)),
        let t := fun i : Fin (n+m) => π (Fin.castAdd 3 i)
        let q := c.length • ∑ i : Fin 3, k (π (Fin.natAdd (n+m) i))
        let h := fun i : Fin n => t (Fin.castAdd m i)
        let l := fun i : Fin m => t (Fin.natAdd n i)
        Body.row p c ((j:ℝ)^4) false true q (k ∘ h) (σ ∘ h) →
        Body.price p c ((j:ℝ)^4) true (k ∘ h) ∈ U → g q (k ∘ h) (σ ∘ h) ≠ 0 →
        x.F.wave m (housingSoftIso x R ζ w) (k ∘ l) (σ ∘ l) ≠ 0 →
        Body.row p c ((j:ℝ)^4) false true q (k ∘ t) (σ ∘ t)) :
    (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w) ∈ hardRow p x first ∧
    (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w) ∈
      QG.Canonical.BindingRanges.rowSpan x p j false Set.univ := by
  let z := (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w)
  let K : Submodule ℂ x.H.E := (Submodule.span ℂ {v |
      ∃ (n : ℕ) (g : Space3 → Sector n), (∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0) ∧
        x.F.wave (n+3) v =ᵐ[volume] Body.sectionWave p x ((j:ℝ)^4) false true Set.univ g}).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  suffices hz : z ∈ K by
    have h₁ : (K : Set x.H.E) ⊆ hardRow p x first :=
      closure_mono (Submodule.span_mono (by
        rintro v ⟨n, g, hzero, hv⟩
        exact ⟨j, hj, n, g, hzero, hv⟩))
    have h₂ : (K : Set x.H.E) ⊆ QG.Canonical.BindingRanges.rowSpan x p j false Set.univ :=
      closure_mono (Submodule.span_mono (by
        rintro v ⟨n, g, hzero, hv⟩
        exact ⟨n, g, true, hzero, hv⟩))
    exact ⟨h₁ hz, h₂ hz⟩
  rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro v hv
  rw [← (x.F.inner v z).tsum_eq]
  have hinner (l : ℕ) : sectorInner (x.F.wave l v) (x.F.wave l z) = 0 := by
    by_cases hl : n+3 ≤ l ∧ l ≤ (n+3) + 2 * ⌈loan ζ R⌉₊
    · obtain ⟨m, rfl⟩ : ∃ m, l = n + m + 3 := ⟨l - (n+3), by omega⟩
      have hm : m ≤ 2 * ⌈loan ζ R⌉₊ := by omega
      let H : n + 3 + m = n + m + 3 := Nat.add_right_comm n 3 m
      let B := x.F.wave m (housingSoftIso x R ζ w)
      let a := ((j:ℝ)^4)
      let A : ℂ := (Real.sqrt ((n+m+3).choose (n+3)) : ℂ) / (n+m+3).factorial * ((n+3).factorial : ℂ)
      let g₀ := housingMarkerResidual (c := c) (p := p) a U g B
      let g₁ : Space3 → Sector (n+m) := fun q k σ => A * g₀ q k σ
      have hW : x.F.wave (n+m+3) z =ᵐ[volume] Body.sectionWave p x a false true Set.univ g₁ := by
        filter_upwards [housingFrequencySplit_wave x R u (housingCutToLowFock x R ζ w) (n+m+3),
          housing_tensorWave_body_occupation H hu₀ _ hu, hrow m hm] with k hz hfix htests
        funext σ
        rw [congrFun hz σ, congrFun hfix σ]
        have hsec := housingMarkerSection_append (x := x) (p := p) a U g B k σ (fun π => htests π σ)
        change ((Real.sqrt ((n+m+3).choose (n+3)) : ℂ) / (n+m+3).factorial) *
          (∑ π : Equiv.Perm (Fin (n+m+3)), Body.sectionWave p x a false true U g (k ∘ π ∘ housing_marker_head n m)
            (σ ∘ π ∘ housing_marker_head n m) * B (k ∘ π ∘ housing_marker_tail n m)
            (σ ∘ π ∘ housing_marker_tail n m)) = _
        rw [hsec, show g₁ = (fun q k σ => A * g₀ q k σ) from rfl, sectionWave_smul]
        simp only [g₀, Pi.smul_apply, smul_eq_mul, A, mul_assoc]
      obtain ⟨z₀, h0, hother⟩ := vacancyFock_singleSector x.F (x.F.valid (n+m+3) z)
      have h0K : z₀ ∈ K := Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n+m, g₁, hother, h0.trans hW⟩)
      have he := vacancyFock_pairing x.F (v := v) (EventuallyEq.refl _ _) h0 hother
      exact he.symm.trans (Submodule.inner_left_of_mem_orthogonal h0K hv)
    · have hz : x.F.wave l z =ᵐ[volume] 0 :=
        (housingFrequencySplit_occupation_support x R ζ u w hu₀ l).mono fun _ h => by
          apply h
          omega
      have h0 : x.F.wave l (0 : x.H.E) =ᵐ[volume] 0 := by
        simpa only [zero_smul] using
          ((⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ : Sectors x.H).wave_smul l 0 0)
      have he := vacancyFock_pairing x.F (v := v) (EventuallyEq.refl _ _) (h0.trans hz.symm)
        (fun q _ => by
          simpa only [zero_smul] using
            ((⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ : Sectors x.H).wave_smul q 0 0))
      exact he.symm.trans (inner_zero_right _)
  simp only [hinner, tsum_zero]

/-- The selected hard section belongs to the full unshifted hard row. -/
theorem housingFrequencySplit_mem_hardRow {R ζ : ℝ} {first j n : ℕ} (hj : first ≤ j)
    (u : (housingHighFock x R).E) (w : (housingSoftSpace x R ζ).E)
    (U : Set ℝ) (g : Space3 → Sector n)
    (hu₀ : ∀ l, l ≠ n+3 → x.F.wave l (u : x.H.E) =ᵐ[volume] 0)
    (hu : x.F.wave (n+3) (u : x.H.E) =ᵐ[volume]
      Body.sectionWave p x ((j:ℝ)^4) false true U g)
    (hrow : ∀ m ≤ 2 * ⌈loan ζ R⌉₊, ∀ᵐ k : Shell (n+m+3) ∂volume,
      ∀ (π : Equiv.Perm (Fin (n+m+3))) (σ : Spins (n+m+3)),
        let t := fun i : Fin (n+m) => π (Fin.castAdd 3 i)
        let q := c.length • ∑ i : Fin 3, k (π (Fin.natAdd (n+m) i))
        let h := fun i : Fin n => t (Fin.castAdd m i)
        let l := fun i : Fin m => t (Fin.natAdd n i)
        Body.row p c ((j:ℝ)^4) false true q (k ∘ h) (σ ∘ h) →
        Body.price p c ((j:ℝ)^4) true (k ∘ h) ∈ U → g q (k ∘ h) (σ ∘ h) ≠ 0 →
        x.F.wave m (housingSoftIso x R ζ w) (k ∘ l) (σ ∘ l) ≠ 0 →
        Body.row p c ((j:ℝ)^4) false true q (k ∘ t) (σ ∘ t)) :
    (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w) ∈ hardRow p x first :=
  (housingFrequencySplit_mem_hardRow_and_rowSpan hj u w U g hu₀ hu hrow).1

/-- Explicit slack needed on the unshifted marker coefficient to absorb the
entire canonical soft count, with no restriction on its spin components. -/
structure HousingMarkerMargins {n : ℕ} (R ζ a : ℝ) (g : Space3 → Sector n) : Prop where
  bands : ∀ h ∈ Set.Ioc (0 : ℝ) (3 * bandwidth R),
    h ∈ Body.low a ∧ h ∉ Body.filling a ∧ h ∉ Body.hardBand a ∧ ¬Body.secondMarker a h
  count : ((n + 2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) + 3 ≤ a ^ 5
  momentum : ∀ q k σ, g q k σ ≠ 0 →
    ‖q + c.length • (∑ i : Fin n, k i)‖ + (2 * ⌈loan ζ R⌉₊ : ℕ) * (3 * bandwidth R) ≤
      a ^ (1 / 16 : ℝ)
  lowEnergy : ∀ q k σ, g q k σ ≠ 0 →
    Body.bandSum c k (Body.low a) + (2 * ⌈loan ζ R⌉₊ : ℕ) * (3 * bandwidth R) ≤ a / 3

/-- The original hard-row closure on the actual product of a marker section
with any vector in the complete canonical soft cut. -/
theorem housingFrequencySplit_mem_hardRow_and_rowSpan_of_margins {R ζ : ℝ} {first j n : ℕ} (hj : first ≤ j)
    (hR : 0 < R) (u : (housingHighFock x R).E) (w : (housingSoftSpace x R ζ).E)
    (U : Set ℝ) (g : Space3 → Sector n)
    (hu₀ : ∀ l, l ≠ n+3 → x.F.wave l (u : x.H.E) =ᵐ[volume] 0)
    (hu : x.F.wave (n+3) (u : x.H.E) =ᵐ[volume] Body.sectionWave p x ((j:ℝ)^4) false true U g)
    (hmargin : HousingMarkerMargins (c := c) R ζ ((j:ℝ)^4) g) :
    (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w) ∈ hardRow p x first ∧
    (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w) ∈
      QG.Canonical.BindingRanges.rowSpan x p j false Set.univ := by
  apply housingFrequencySplit_mem_hardRow_and_rowSpan hj u w U g hu₀ hu
  intro m hm
  let W := housingSoftIso x R ζ w
  have hsoft : soft x R ζ W := by
    have h : W ∈ Set.range (housingSoftIso x R ζ) := ⟨w, rfl⟩
    rwa [housingSoftIso_range] at h
  let a := (j:ℝ)^4
  let H : n + 3 + m = n + m + 3 := Nat.add_right_comm n 3 m
  have hsp (π : Equiv.Perm (Fin (n+m+3))) : ∀ᵐ k : Shell (n+m+3) ∂volume,
      (∃ i : Fin m, 3 * bandwidth R < frequency c (k (π (Fin.castAdd 3 (Fin.natAdd n i))))) →
        x.F.wave m W (k ∘ π ∘ Fin.castAdd 3 ∘ Fin.natAdd n) = 0 := by
    let ρ := π * (housing_permute_marker n m).symm
    have hρ (k : Shell (n+m+3)) : (shellParts H ρ k).2 = k ∘ π ∘ Fin.castAdd 3 ∘ Fin.natAdd n := by
      funext i
      have he := (housing_permute_marker n m).symm_apply_eq.mpr
        (housing_permute_marker_soft (n := n) i).symm
      change k ((π * (housing_permute_marker n m).symm) (housing_marker_tail n m i)) = _
      simp only [Equiv.Perm.mul_apply, he, Function.comp_apply]
    have h0 := (shellParts_preserving H ρ).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (hsoft m))
    refine h0.mono fun k hk hs => ?_
    rw [hρ k] at hk
    exact hk (Or.inr hs)
  have hp : ∀ᵐ k : Shell (n+m+3) ∂volume, ∀ i : Fin (n+m+3), 0 < frequency c (k i) := by
    apply ae_all_iff.mpr
    intro i
    exact ((Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+m+3) => (volume : Measure Space3)) i).ae
      QG.Boson.ae_momentum_ne_zero).mono fun k hn =>
        mul_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) (norm_pos_iff.mpr hn)
  filter_upwards [ae_all_iff.mpr hsp, hp] with k hk hpos
  intro π σ
  dsimp only
  intro hbody _ hg hw
  let q := c.length • ∑ i : Fin 3, k (π (Fin.natAdd (n+m) i))
  let t := fun i : Fin (n+m) => π (Fin.castAdd 3 i)
  let k₀ : Shell n := k ∘ t ∘ Fin.castAdd m
  let k₁ : Shell m := k ∘ t ∘ Fin.natAdd n
  let σ₀ : Spins n := σ ∘ t ∘ Fin.castAdd m
  let σ₁ : Spins m := σ ∘ t ∘ Fin.natAdd n
  have hb (i : Fin m) : frequency c (k₁ i) ≤ 3 * bandwidth R := by
    by_contra! h
    exact hw (congrFun (hk π ⟨i, h⟩) _)
  have hres : HousingSoftResidual c a k₁ :=
    ⟨fun i => (hmargin.bands _ ⟨hpos _, hb i⟩).1,
      fun i => (hmargin.bands _ ⟨hpos _, hb i⟩).2.1,
      fun i => (hmargin.bands _ ⟨hpos _, hb i⟩).2.2.1,
      fun i => (hmargin.bands _ ⟨hpos _, hb i⟩).2.2.2⟩
  have hcap : (∑ i, frequency c (k₁ i)) ≤ (2 * ⌈loan ζ R⌉₊ : ℕ) * (3 * bandwidth R) := by
    calc
      _ ≤ ∑ _ : Fin m, 3 * bandwidth R := Finset.sum_le_sum fun i _ => hb i
      _ = (m : ℝ) * (3 * bandwidth R) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by unfold bandwidth; positivity)
  have hn : ((n+m : ℕ) : ℝ) + 3 ≤ a^5 :=
    (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_left hm n)) 3).trans hmargin.count
  have h := housing_hardRow_test_append q k₀ k₁ σ₀ σ₁ hbody hres hn
    ((add_le_add le_rfl hcap).trans (hmargin.momentum q k₀ σ₀ hg))
    ((add_le_add le_rfl hcap).trans (hmargin.lowEnergy q k₀ σ₀ hg))
  have hK : Fin.addCases k₀ k₁ = k ∘ t := funext (Fin.addCases_castAdd_natAdd (k ∘ t))
  have hσ : Fin.addCases σ₀ σ₁ = σ ∘ t := funext (Fin.addCases_castAdd_natAdd (σ ∘ t))
  rwa [hK, hσ] at h

/-- Membership in the full hard row follows from the unshifted marker margins. -/
theorem housingFrequencySplit_mem_hardRow_of_margins {R ζ : ℝ} {first j n : ℕ} (hj : first ≤ j)
    (hR : 0 < R) (u : (housingHighFock x R).E) (w : (housingSoftSpace x R ζ).E)
    (U : Set ℝ) (g : Space3 → Sector n)
    (hu₀ : ∀ l, l ≠ n+3 → x.F.wave l (u : x.H.E) =ᵐ[volume] 0)
    (hu : x.F.wave (n+3) (u : x.H.E) =ᵐ[volume] Body.sectionWave p x ((j:ℝ)^4) false true U g)
    (hmargin : HousingMarkerMargins (c := c) R ζ ((j:ℝ)^4) g) :
    (housingFrequencySplit x R).pair u (housingCutToLowFock x R ζ w) ∈ hardRow p x first :=
  (housingFrequencySplit_mem_hardRow_and_rowSpan_of_margins hj hR u w U g hu₀ hu hmargin).1

end QG.Scalar.Records
