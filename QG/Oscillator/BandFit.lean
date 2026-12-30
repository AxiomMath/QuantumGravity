import QG.Oscillator.SymbolFit

/-! A single vacuum filter realizes all rows and columns of a compact
real matrix family, including the vacuum. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel

variable {H : Hilbert} {n r l : ℕ} {hbar R ε a : ℝ} {σ : Fin n → ℂ}
  {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem band_uniform {K : X → Entries n} (h : ∀ x, BandMatrix σ r (K x))
    (hc : ∀ i j, Continuous fun x => K x i j) :
    ∃ B : ℝ, 0 < B ∧ ∀ x i j, ‖K x i j‖ ≤ B := by
  choose S hs hb using fun i j => compact_coeff_bound (hc i j)
  let t := lowBand n r
  let B := ∑ i ∈ t, ∑ j ∈ t, S i j
  have hn (i) : 0 ≤ ∑ j ∈ t, S i j := Finset.sum_nonneg fun j _ => (hs i j).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hn i
  refine ⟨1+B,by positivity,fun x i j => ?_⟩
  by_cases hz : K x i j = 0
  · rw [hz,norm_zero]; positivity
  obtain ⟨hi,hj⟩ := (h x).band i j hz
  exact (hb i j x).trans ((Finset.single_le_sum (f := S i) (fun k _ => (hs i k).le)
    (mem_lowBand.mpr hj)).trans ((Finset.single_le_sum (fun k _ => hn k) (mem_lowBand.mpr hi)).trans
      (le_add_of_nonneg_left zero_le_one)))

private theorem band_disk (n r : ℕ) (hbar : ℝ) (hR : 0 ≤ R) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Entries n, (∀ i j, ‖K i j‖ ≤ B) → ∀ p : Polynomial ℝ,
      ∀ ε : ℝ, 0 ≤ ε → DiskBound (jointSymbol n hbar p) (R+2*r) ε →
        DiskBound (bandSymbol hbar r K p) R (C*ε) := by
  choose S hs hb using fun i j : Occupation n => sandwich_bound hbar i j R hR
  let t := lowBand n r
  let A := ∑ i ∈ t, ∑ j ∈ t, B * S i j
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg hB.le (hs i j).le
  refine ⟨1+A,by positivity,fun K hK p ε he hp z hz => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he)
  simp only [bandSymbol,map_sum,A,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have h₁ : (level i : ℝ) ≤ r := Nat.cast_le.mpr (mem_lowBand.mp hi)
  have h₂ : (level j : ℝ) ≤ r := Nat.cast_le.mpr (mem_lowBand.mp hj)
  have hd := hb i j _ _ he (hp.mono (by linarith))
  rw [mul_assoc]
  exact (hd.smul _ z hz).trans (mul_le_mul_of_nonneg_right (hK i j)
    (mul_nonneg (hs i j).le he))

private theorem band_error (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    {K : Entries n} (h : BandMatrix σ r K) {B : ℝ} (hB : 0 < B) (hb : ∀ i j, ‖K i j‖ ≤ B)
    {p : Polynomial ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hp : FilterFit hbar (fun m : Occupation n => if m = 0 then 1 else 0) a R ε l r p)
    (i j : Occupation n) :
    EntryBound (2*r) (r+1) a ((1 + ((lowBand n r).card : ℝ)^2 * B) * ε)
      i j (weylEntry hh U (bandSymbol hbar r K p) i j - K i j) := by
  let t := lowBand n r
  have hsum : (∑ _μ ∈ t, ∑ _ν ∈ t, B*ε) ≤ (1 + (t.card : ℝ)^2 * B)*ε := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    linarith
  conv_rhs => rw [h.sum_units i j]
  rw [weylEntry_bandSymbol,← Finset.sum_sub_distrib]
  refine EntryBound.mono (EntryBound.sum (s := t) (c := fun _ => ∑ _ν ∈ t, B * ε) ?_)
    le_rfl le_rfl (by positivity) hsum
  intro μ hμ
  rw [← Finset.sum_sub_distrib]
  refine EntryBound.sum (c := fun _ => B*ε) fun ν hν => ?_
  rw [← mul_sub]
  exact ((weylEntry_sandwich_vacuum_bound hh U hp ha he (mem_lowBand.mp hμ)
    (mem_lowBand.mp hν) i j).mul (K μ ν)).mono le_rfl le_rfl (by positivity)
    (mul_le_mul_of_nonneg_right (hb μ ν) he)

theorem fit_band (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (hn : 0 < n)
    (hσ : ∀ k, σ k ^ 2 = 1) (J : ℕ) {K : X → Entries n} (h : ∀ x, BandMatrix σ r (K x))
    (hc : ∀ i j, Continuous fun x => K x i j) (ha : 0 < a) (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ M, SymbolFamily M ∧ ∀ x, SymbolFit hh U σ J r (2*r) a R ε 0 (K x) (M x) := by
  obtain ⟨B,hB,hb⟩ := band_uniform h hc
  obtain ⟨C,hC,hd⟩ := band_disk n r hbar hR hB
  obtain ⟨D,hD,hg⟩ := growth_absorb (n := n) (half_lt_self ha) (2*r)
  let A := 1 + ((lowBand n r).card : ℝ)^2 * B
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨δ,hδ,hδ₁,hδ₂⟩ := choose_tolerance hC (mul_pos hA hD) he
  obtain ⟨p,hp⟩ := filter_vacuum hn hh (half_pos ha) (R+2*r) hδ (J+1+2*r) r
  refine ⟨_,bandSymbol_family hbar r hc p,fun x => SymbolFit.of_entryBound
    ((h x).even hh U hσ p) ?_ ?_ (band_error hh U (h x) hB (hb x) (half_pos ha).le hδ.le hp)
    (mul_nonneg hA.le hδ.le) ?_ hg⟩
  · intro i
    rw [sub_zero]
    exact bandSymbol_dvd _ hp.jet i
  · rw [sub_zero]
    exact (hd (K x) (hb x) p δ hδ.le hp.disk).weaken hδ₁
  · rw [mul_right_comm]
    exact hδ₂

end QG.Oscillator
