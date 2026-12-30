import QG.Scalar.Scattering.LateTime.Angles.LateCutLow
import QG.Scalar.Scattering.LateTime.Waves.LateOpeningTest
import QG.Scalar.Scattering.LateTime.Groups.LateGrouped

/-! Cartesian profiles and incident support for the two marked cut sectors. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private lateCutLow_rep from QG.Scalar.Scattering.LateTime.Angles.LateCutLow
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

theorem late_cut_profile {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H}
    (p : Packets x) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) :
    ∃ C ≥ (0 : ℝ), ∀ {δ R D : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 →
      R ∈ Set.Ioc (0 : ℝ) 1 → 0 ≤ D → ∀ (j : MarkKind) {g : Amp},
      LateLeg g δ D → (∀ k, g k ≠ 0 → ‖k‖ ∈ Set.Icc δ (R^2/32)) →
      ∀ m, ∃ u : Sector m, S.wave m (cutMark (lateShear c) S B j g) =ᵐ[volume] u ∧
        LateTreeProfile u (δ^2/32) (C*D/δ^15) ∧
        LateGroupBand (fun _ => (0 : Fin 1)) u δ (R^2/32) := by
  have hFirst : 300 ≤ (lateShear c).cut.first := (lateShear_spec c).2.1
  obtain ⟨A, hA, hK⟩ := late_shear_entry_of_jet c (lateShear c).cut hFirst (late_shear_jet c)
  let N : ℝ := 8 * (Fintype.card Component : ℝ)
  have hN : 0 ≤ N := by positivity
  let C := 1 + N*A
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro δ R D hδ hR hD j g hg hs m
  let v := cutMark (lateShear c) S B j g
  let z := T (markComplex j (orderedShift S) g)
  let L := C*D/δ^15
  have hPow : 0 < δ^15 := pow_pos hδ.1 _
  have hL : 0 ≤ L := div_nonneg (mul_nonneg hC hD) hPow.le
  have hSinglePrice : D ≤ L := (le_div_iff₀ hPow).mpr (by
    calc
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.1.le hδ.2) hD
      _ = 1 * D := by rw [mul_one, one_mul]
      _ ≤ C * D := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hN hA)) hD)
  have hPairPrice : N*(A/δ^15)*D ≤ L := by
    change N*(A/δ^15)*D ≤ C*D/δ^15
    rw [show N*(A/δ^15)*D = (N*A*D)/δ^15 by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD) hPow.le
  have hSmall : δ^2/32 ≤ δ := by
    nlinarith only [hδ.1.le, mul_le_mul_of_nonneg_left hδ.2 hδ.1.le]
  have hUpper : R^2/32 ≤ 1 := by
    nlinarith only [pow_le_one₀ hR.1.le hR.2 (n := 2)]
  have hv : v = p.single g + Complex.I • orderedCount S 2 z :=
    cutMark_ordered p hT B hF j hg.valid
  have hDecomp (s : ℕ) : S.wave s v =ᵐ[volume]
      S.wave s (p.single g) + Complex.I • S.wave s (orderedCount S 2 z) := by
    rw [hv]
    exact (S.wave_add _ _ _).trans (EventuallyEq.rfl.add (S.wave_smul _ _ _))
  have hSingleOther (s : ℕ) (hne : s ≠ 1) : S.wave s (p.single g) =ᵐ[volume] 0 := by
    have h := single_wave_others p hg.valid s hne
    rw [hF] at h
    exact h
  by_cases hm₁ : m = 1
  · subst m
    have hSingle : S.wave 1 (p.single g) =ᵐ[volume] oneBody g := by
      have h := single_wave p hg.valid
      rw [hF] at h
      exact h
    have hWave : S.wave 1 v =ᵐ[volume] oneBody g := by
      filter_upwards [hDecomp 1, hSingle, orderedCount_wave_other S (by decide : (1 : ℕ) ≠ 2) z]
        with k hk h₁ h₂
      simp only [hk, Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, smul_zero, add_zero]
    have hBand {k : Shell 1} {i : Spins 1} (hk : oneBody g k i ≠ 0) :
        ‖k 0‖ ∈ Icc δ (R^2/32) :=
      hs _ (fun he => hk (congrFun he (i 0)))
    refine ⟨oneBody g, hWave, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k i
      exact ((hg.regular (i 0)).1 (k 0)).trans hSinglePrice
    · intro k i hk a
      fin_cases a
      exact ⟨hSmall.trans (hBand hk).1, (hBand hk).2.trans hUpper⟩
    · intro k l i
      exact ((hg.regular (i 0)).2.1 (k 0) (l 0)).trans
        (mul_le_mul hSinglePrice (norm_le_pi_norm (k - l) 0) (norm_nonneg _) hL)
    · intro k i hk a
      rw [show a = 0 from Subsingleton.elim _ _]
      simpa [lateGrouped, Fin.sum_univ_one] using hBand hk
  by_cases hm₂ : m = 2
  · subst m
    let F (i : Spins 2) := lateOpeningRep c (lateShear c).cut j g i
    let u : Sector 2 := fun k i => Complex.I * F i (k 0,k 1)
    have hWave2 : S.wave 2 v =ᵐ[volume] Complex.I • S.wave 2 z := by
      filter_upwards [hDecomp 2, hSingleOther 2 (by decide), orderedCount_wave_same S 2 z]
        with k hk h₁ h₂
      simp only [hk, Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, zero_add]
    have hRep (i : Spins 2) : (fun k : Shell 2 => S.wave 2 z k i) =ᵐ[volume]
        fun k => F i (k 0,k 1) := by
      let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
      have he : MeasurePreserving e volume ((volume : Measure Space3).prod volume) :=
        volume_preserving_finTwoArrow Space3
      filter_upwards [he.quasiMeasurePreserving.ae (late_opening_rep p hT hF j hg.valid i)] with k hk
      change S.wave 2 z ![k 0,k 1] i = F i (k 0,k 1) at hk
      have heq : ![k 0,k 1] = k := by funext l; fin_cases l <;> rfl
      rwa [heq] at hk
    have hWave : S.wave 2 v =ᵐ[volume] u := by
      filter_upwards [hWave2, ae_all_iff.mpr hRep] with k hk hRows
      funext i
      simp only [hk, Pi.smul_apply, smul_eq_mul, hRows i, u]
    have hRegular (i : Spins 2) := late_opening_regular c (lateShear c).cut
      (div_nonneg hA hPow.le) hD (hK δ hδ) j g hg.regular i
    refine ⟨u, hWave, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k i
      simp only [u, norm_mul, Complex.norm_I, one_mul]
      exact ((hRegular i).1 _).trans hPairPrice
    · intro k i hk a
      have hRow : F i (k 0,k 1) ≠ 0 := right_ne_zero_of_mul hk
      obtain ⟨⟨h₀, hl₀⟩, ⟨h₁, hl₁⟩⟩ := lateCutLow_rep c hδ hR j g hs i (k 0,k 1) hRow
      fin_cases a
      · exact ⟨hl₀.le, h₀.trans hR.2⟩
      · exact ⟨hl₁.le, h₁.trans hR.2⟩
    · intro k l i
      have hPair : ‖((k 0,k 1) : Space3 × Space3) - (l 0,l 1)‖ ≤ ‖k-l‖ := by
        rw [Prod.norm_def]
        exact max_le (norm_le_pi_norm (k-l) 0) (norm_le_pi_norm (k-l) 1)
      simp only [u, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
      exact ((hRegular i).2.1 _ _).trans (mul_le_mul hPairPrice hPair (norm_nonneg _) hL)
    · intro k i hk a
      have hParent : g (k 0 + k 1) ≠ 0 := by
        intro he
        exact (right_ne_zero_of_mul hk) (show F i (k 0,k 1) = 0 by simp [F, lateOpeningRep, he])
      rw [show a = 0 from Subsingleton.elim _ _]
      simpa [lateGrouped, Fin.sum_univ_two] using hs _ hParent
  · have hWave : S.wave m v =ᵐ[volume] 0 := by
      filter_upwards [hDecomp m, hSingleOther m hm₁, orderedCount_wave_other S hm₂ z]
        with k hk h₁ h₂
      simp only [hk, Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, smul_zero, add_zero]
    refine ⟨0, hWave, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k i
      simpa only [Pi.zero_apply, norm_zero] using hL
    · intro k i hk
      exact (hk rfl).elim
    · intro k l i
      simpa only [Pi.zero_apply, sub_self, norm_zero] using mul_nonneg hL (norm_nonneg (k-l))
    · intro k i hk
      exact (hk rfl).elim

end QG.Scalar.Scattering
