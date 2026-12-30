import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolSeries

/-! The overlap-normalized symbol of the fixed uncompressed colour prefix. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The fixed-prefix uncut colour symbol is the finite sum of the two
physical zero-spectator entries. The coherent overlap cancels the full
spectator series, and the square-root shell scale is retained in each entry.
The ket is on the maximal laboratory energy graph of order 253. -/
theorem idealColourUncut_prefix_symbol
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (i : Fin 2) (M : ℕ)
    (T : (((S.fock c.hbar).energy).power 253).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (((S.fock c.hbar).energy).power 253).domain,
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T v))) :
    ∃ B : ℕ → Op H,
      (∀ n (x y : H.E), ⟪x, B n y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) ∧
      ∀ {a b : Amp}, Amplitude a → Amplitude b →
        ∀ hbdom : S.expVec b ∈ (((S.fock c.hbar).energy).power 253).domain,
          ⟪S.expVec a, T ⟨S.expVec b, hbdom⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ =
          ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
            (⟪datedGapPower S 2 a, wickVertexDyadic_physicalSymmetry S (B n) (datedGapPower S 1 b)⟫_ℂ +
            ⟪datedGapPower S 1 a, wickVertexDyadic_physicalSymmetry S (B n) (datedGapPower S 2 b)⟫_ℂ) := by
  let E := ((S.fock c.hbar).energy).power 253
  let A := idealColourCutReferencePrefix w S V i M
  obtain ⟨Z, r, _, _, hZ, hRate⟩ := idealColourUncut_prefix_limit P R hρ hρ₀ hρ₁ w S V hV i M
  have hBound (u : E.domain) {z : H.E} (hz : Graph E (u : H.E) z) :
      ‖T u‖ ≤ ‖A 0‖ * ‖(u : H.E)‖ + r 0 * ‖z‖ := by
    have hSame : T u = Z u := tendsto_nhds_unique (hT u) (hZ u)
    calc
      ‖T u‖ = ‖A 0 (u : H.E) - (A 0 (u : H.E) - T u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A 0 (u : H.E)‖ + ‖A 0 (u : H.E) - T u‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ((A 0).le_opNorm _) (hSame ▸ hRate 0 u hz)
  choose B hB hBlock using fun m =>
    idealColourUncut_prefix_contact P R hρ hρ₀ hρ₁ w S V hV i M T hT m
  have hMatrix (m n : ℕ) (x y : H.E) :
      ⟪x, B m n y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S m n x y + conj (idealColourContact P R ρ w S m n y x)) :=
    hB m n x y
  refine ⟨B 0, hMatrix 0, ?_⟩
  intro a b ha hb hbdom
  let v : E.domain := ⟨S.expVec b, hbdom⟩
  obtain ⟨Q, hQ, hConv⟩ := idealColourSymbol_count_tendsto S c.hbar 253 T hBound v
  have hQ' (k : ℕ) : (Q k : H.E) = datedGapPower S k b := hQ k
  have hFix (k : ℕ) (f : Amp) : countNumberSector S k (datedGapPower S k f) = datedGapPower S k f := by
    change orderedCount S k (orderedCount S k (S.expVec f)) = orderedCount S k (S.expVec f)
    rw [orderedCount_count, ite_eq_left rfl]
  have hFixQ (k : ℕ) : countNumberSector S k (Q k : H.E) = (Q k : H.E) := by
    rw [hQ', hFix]
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
  let L (n : ℕ) := wickVertexDyadic_physicalSymmetry S (B 0 n)
  let U := ∑ n ∈ J, ⟪datedGapPower S 2 a, L n (datedGapPower S 1 b)⟫_ℂ
  let D := ∑ n ∈ J, ⟪datedGapPower S 1 a, L n (datedGapPower S 2 b)⟫_ℂ
  have hUp (m : ℕ) : ⟪datedGapPower S (2+m) a, T (Q (1+m))⟫_ℂ =
      (pairAmp a b ^ m / m.factorial) * U := by
    dsimp only [U]
    rw [hBlock m (Or.inl ⟨rfl, rfl⟩) _ _ (hFix _ _) (hFixQ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [hQ']
    exact (idealColourContact_projected_blocks P R ρ hρ₀ hρ₁ w S m n (B m n) (B 0 n)
      (hMatrix m n) (hMatrix 0 n) ha hb).1
  have hDown (m : ℕ) : ⟪datedGapPower S (1+m) a, T (Q (2+m))⟫_ℂ =
      (pairAmp a b ^ m / m.factorial) * D := by
    dsimp only [D]
    rw [hBlock m (Or.inr ⟨rfl, rfl⟩) _ _ (hFix _ _) (hFixQ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [hQ']
    exact (idealColourContact_projected_blocks P R ρ hρ₀ hρ₁ w S m n (B m n) (B 0 n)
      (hMatrix m n) (hMatrix 0 n) ha hb).2
  have hOff (j k : ℕ) (hjk : ¬∃ m : ℕ, (j = 2+m ∧ k = 1+m) ∨ (j = 1+m ∧ k = 2+m)) :
      ⟪datedGapPower S j a, T (Q k)⟫_ℂ = 0 :=
    idealColourUncut_prefix_nonadjacent P R ρ w S V hV i M T hT hjk _ _ (hFix _ _) (hFixQ _)
  have hPair := idealColourSymbol_sum S a b (fun k => T (Q k)) (T v) hConv U D hUp hDown hOff
  change ⟪S.expVec a, T v⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ = _
  rw [hPair, S.coherent_pair ha hb, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  exact (Finset.sum_add_distrib (s := J)).symm

/-- The physical displacement-vacuum normalization multiplies the numerator
and overlap by the same two nonzero Gaussian factors. -/
theorem idealColourSymbol_displaced_ratio (S : Sectors H) {E : PartialOp H}
    (T : E.domain →ₗ[ℂ] H.E) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (hbdom : S.expVec b ∈ E.domain) :
    let hDdom : S.displacement b (S.expVec 0) ∈ E.domain :=
      S.displacement_vac hb ▸ E.domain.smul_mem _ hbdom
    ⟪S.displacement a (S.expVec 0), T ⟨S.displacement b (S.expVec 0), hDdom⟩⟫_ℂ /
        ⟪S.displacement a (S.expVec 0), S.displacement b (S.expVec 0)⟫_ℂ =
      ⟪S.expVec a, T ⟨S.expVec b, hbdom⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ := by
  intro hDdom
  let γ (f : Amp) := Complex.exp (-pairAmp f f / 2)
  have hγ (f : Amp) : γ f ≠ 0 := Complex.exp_ne_zero _
  have hKet : (⟨S.displacement b (S.expVec 0), hDdom⟩ : E.domain) =
      γ b • (⟨S.expVec b, hbdom⟩ : E.domain) := Subtype.ext (S.displacement_vac hb)
  rw [hKet, map_smul, S.displacement_vac ha, S.displacement_vac hb,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  change (conj (γ a) * (γ b * _)) / (conj (γ a) * (γ b * _)) = _
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 (hγ a)) (hγ b))]

end QG.Scalar.Dynamics.Radiation
