import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourVacuum
import QG.Scalar.Scattering.Products.SingleRange

/-! Annular count support of the literal projected shells on a one-particle input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson QG.Scalar.Fields

private theorem annular_projection_of_countOne {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {ann : Set Space3} (ha : MeasurableSet ann) {J : Set ℝ} (hJ : MeasurableSet J)
    (v : H.E) (hv : (S.fock ħ).number.P {1} v = v)
    (hOne : ∀ᵐ k : Shell 1 ∂volume,
      (relativeEntry_countBandNumber ann ha).value 1 k ∈ J ∨ S.wave 1 v k = 0) :
    ((relativeEntry_countBandNumber ann ha).spectral S).P J v = v := by
  apply S.ext
  intro n
  have hProjection := (relativeEntry_countBandNumber ann ha).spectral_event S J hJ n v
  by_cases hn : n = 1
  · subst n
    filter_upwards [hProjection, hOne] with k hk hOne
    rw [hk]
    rcases hOne with h | h
    · exact ite_eq_left h
    · rw [h, ite_self]
  · have hNumber := (S.fock ħ).count {1} (measurableSet_singleton 1) n v
    filter_upwards [hProjection, hNumber] with k hk hN
    have hz : S.wave n v k = 0 := by
      rw [hv] at hN
      simpa only [Sectors.fock, Set.mem_singleton_iff, Nat.cast_eq_one, ite_eq_right hn] using hN
    rw [hk, hz, ite_self]

/-- A one-particle input cannot distinguish the capped profile from its value at zero. -/
theorem poleShell_compare {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D wE wSq : ℝ) (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I S 0 (fun a => if a = 0 then F a else 0) D u v)
    (v : H.E) (hv : (S.fock c.hbar).number.P {1} v = v) :
    wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v =
      wickVertexDyadic_projectedShell S c.hbar wE wSq (V + V.adjoint) v := by
  let G (a : ℕ) := if a = 0 then F a else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by
    dsimp only [G]
    split
    · exact hF a
    · norm_num
  have hRef (a : ℕ) (ha : 0 < a) : G a = 0 := by
    simp [G, Nat.ne_of_gt ha]
  have hEqual (a : ℕ) (ha : (a : ℝ) < 1) : F a = G a := by
    have hzero : a = 0 := Nat.lt_one_iff.mp (by exact_mod_cast ha)
    simp [G, hzero]
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have hAnn : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  let P := ((relativeEntry_countBandNumber ann hAnn).spectral S).P (Iio 2)
  have hFix : P v = v := by
    apply annular_projection_of_countOne S c.hbar hAnn measurableSet_Iio v hv
    refine Eventually.of_forall fun k => Or.inl ?_
    simp only [Set.mem_Iio, relativeEntry_countBandNumber, Fin.sum_univ_one]
    split <;> norm_num
  let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) -
    wickVertexDyadic_projectedShell S c.hbar wE wSq (V + V.adjoint)
  have hComp : M.comp P = 0 := by
    simpa only [one_add_one_eq_two] using
      (wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap 0 F G hF hG hCap
        hRef (threshold := 1) hEqual D wE wSq U V hU hV).1
  have h := DFunLike.congr_fun hComp v
  change M (P v) = 0 at h
  rw [hFix, sub_apply, sub_eq_zero] at h
  exact h

/-- If the input band lies below the active annulus, the shell vanishes on the single. -/
theorem poleShell_offBand {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {x : Realized c} (S : Sectors x.H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D wE wSq : ℝ) (U : Op x.H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (p : Packets x) (hFS : x.F = S.fock c.hbar) {a b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {g : Amp} (hg : Amplitude g) (hband : inBand (a/L) (b/L) g) (h : 24*b*s*ℓ < L) :
    wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) (p.single g) = 0 := by
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have hAnn : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  let P := ((relativeEntry_countBandNumber ann hAnn).spectral S).P (Iio 1)
  have hOne : (S.fock c.hbar).number.P {1} (p.single g) = p.single g := by
    rw [← hFS]
    exact (single_range p _).2 ⟨g, hg, rfl⟩
  have hUpper : b / L ∈ Ioo 0 (1 / (24*s*ℓ)) := by
    have hDen : 0 < 24*s*ℓ := mul_pos (mul_pos (by norm_num) hs) (zero_lt_one.trans_le hℓ)
    refine ⟨div_pos hb hL, (div_lt_div_iff₀ hL hDen).2 ?_⟩
    linarith only [h, show b * (24*s*ℓ) = 24*b*s*ℓ by ring]
  have hFix : P (p.single g) = p.single g := by
    apply annular_projection_of_countOne S c.hbar hAnn measurableSet_Iio _ hOne
    have hEval : MeasurePreserving (fun k : Shell 1 => k 0) volume volume :=
      volume_preserving_funUnique (Fin 1) Space3
    have hWave : S.wave 1 (p.single g) =ᵐ[volume] oneBody g := by
      simpa only [hFS, Sectors.fock] using single_wave p hg
    filter_upwards [hWave, hEval.quasiMeasurePreserving.ae hband] with k hWave hBand
    by_cases hk : k 0 ∈ ann
    · refine Or.inr ?_
      have hOut : ‖k 0‖ ∉ Icc (a/L) (b/L) :=
        fun hz => (not_lt_of_ge hk.1) (hz.2.trans_lt hUpper.2)
      rw [hWave]
      funext i
      simp only [oneBody, hBand hOut, Pi.zero_apply]
    · refine Or.inl ?_
      simp [relativeEntry_countBandNumber, hk]
  have hComp := (wickVertexDyadic_projectedShell_annulusVacuum C c R ρ hs hℓ I hI
    S cap F hF hCap D wE wSq U hU).1
  have he := DFunLike.congr_fun hComp (p.single g)
  change wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) (P (p.single g)) = 0 at he
  rwa [hFix] at he

end QG.Scalar.Scattering
