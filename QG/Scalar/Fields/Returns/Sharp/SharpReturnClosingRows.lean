import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentRows
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalModeSupport
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondAnnulus

/-! The finite annular projector on the actual closing output of the
normalized no-hard row. The same packet is in the centered compressed bin. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson

variable {c : Constants} {x : Realized c}

/-- The physical closing column retains the incident lower energy and the
exact exterior occupation. Uniformly on the compact duration set the
positive annular count test has a positive norm. -/
theorem sharpReturn_closing_rows_of_annularTests
    (S : Sectors x.H) (w : Field x) (z : Label) (L b : ℝ) {I : Set ℝ}
    {V : Set Space3} (hV : MeasurableSet V) (K : ℕ) {μ δ d : ℝ}
    (hTests : SharpReturnAnnularTests S w z L b I V hV K μ)
    (hVband : ∀ k ∈ V, frequency c k ∈ Icc δ 1)
    (v : ℕ → x.H.E)
    (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hIn : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        (∀ j, k j ∉ V ∧ frequency c (k j) ≤ 1) ∧ n = i^8+i^8+3 ∧
        d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) :
    let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
    ∀ᶠ i : ℕ in atTop, ∀ t ∈ I,
      let y := Q (x.J.symm (sharpReturnSecond w z L b t (x.J (v i))))
      let N : ℕ := i^8+i^8+3
      let a : ℝ := (i:ℝ)^4
      μ ≤ ‖y‖ ∧
        ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n y k σ ≠ 0 →
          (n:ℝ) ∈ Icc (N:ℝ) ((N:ℝ)+K) ∧
          (∃ j, δ ≤ frequency c (k j)) ∧ (∀ j, frequency c (k j) ≤ 1) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
  filter_upwards [hNorm,hIn] with i hi hIn_i t ht
  dsimp only at hIn_i ⊢
  let U := (x.J.trans (sharpReturnSecond w z L b t)).trans x.J.symm
  let N : ℕ := i^8+i^8+3
  have hLocal := hTests.2.2.1 t
  have hcount := sharpReturn_localKick_count_enclosure S hV U hLocal
    (v := v i) (l := (N:ℝ)) (r := (N:ℝ)) (fun n => (hIn_i n).mono fun _ h σ hn => by
      obtain ⟨hK, hN, _⟩ := h σ hn
      exact ⟨fun j => (hK j).1, by simp only [hN, N, mem_Icc, le_refl, and_self]⟩) K
  have henergy := sharpReturn_localKick_frequency_energy c S hV
    (fun k hk => (hVband k hk).2) U hLocal (v := v i)
    (fun n => (hIn_i n).mono fun _ h σ hn => ⟨(h σ hn).1,(h σ hn).2.2⟩) K
  refine ⟨hTests.1 t ht (v i) hi
    (fun n => (hIn_i n).mono fun _ h σ hn j => ((h σ hn).1 j).1), ?_⟩
  intro n
  filter_upwards [hcount n, henergy n] with k hc he σ hn
  obtain ⟨⟨j,hj⟩,hN⟩ := hc σ hn
  exact ⟨hN,⟨j,(hVband (k j) hj).1⟩,he σ hn⟩

/-- Choose the normalized incident rows once in the specified compressed
bins. For every admissible dilation, strength and compact duration set,
take the bounded annular projection of their actual closing kick. -/
theorem sharpReturn_incident_and_closing_rows
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) {R : Radius} {p : Body.Calibration R} {F : Factors x} (M : Body.Assignment F p) :
    ∃ e > (0:ℝ), ∃ d > (0:ℝ), ∃ v : ℕ → x.H.E,
      (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
        ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
        M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i) ∧
      (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
        ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
          n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) ∧
      ∀ (z : Label), commutingShift z = 0 → Annular (amplitude c.hbar z) →
        0 < normAmp (amplitude c.hbar z) → (∀ k, e ≤ ‖k‖ → amplitude c.hbar z k = 0) →
        (Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z))) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {b : ℝ}, b ≠ 0 →
      ∀ {I : Set ℝ}, IsCompact I → I.Nonempty → I ⊆ Ioi 0 →
      ∃ a₀ > (0:ℝ),
        let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
        ∃ hV : MeasurableSet V, ∃ K : ℕ, ∃ μ > (0:ℝ),
          SharpReturnAnnularTests S w z L b I V hV K μ ∧
          (∀ᶠ i : ℕ in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
            S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V) ∧
          let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
          ∀ᶠ i : ℕ in atTop, ∀ t ∈ I,
            let y := Q (x.J.symm (sharpReturnSecond w z L b t (x.J (v i))))
            let N : ℕ := i^8+i^8+3
            let a : ℝ := (i:ℝ)^4
            μ ≤ ‖y‖ ∧
              ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n y k σ ≠ 0 →
                (n:ℝ) ∈ Icc (N:ℝ) ((N:ℝ)+K) ∧
                (∃ j, c.length*a₀ ≤ frequency c (k j)) ∧ (∀ j, frequency c (k j) ≤ 1) ∧
                d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
  obtain ⟨e,he,hTests⟩ := sharpReturn_secondPhysical_boundedSoftAnnular A S B hx
  obtain ⟨d,hd,v,hRows,hBounds,hSoft⟩ := sharpReturn_incident_rows M
  have hWave : x.F.wave = S.wave := by
    unfold Realized.F
    rw [hx]
    rfl
  refine ⟨e,he,d,hd,v,hRows,hBounds,?_⟩
  intro z hz hAnn hnonzero hLabel hflight L hL b hb I hI hne hpos
  obtain ⟨a₀,ha₀,hVband,hV,K,μ,hμ,hTest⟩ := hTests w z hz hAnn hnonzero hLabel hflight hL hb hI hne hpos
  let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
  have hlength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hδ : 0 < min a₀ (1/c.length) := lt_min ha₀ (by positivity)
  have hIn : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        (∀ j, k j ∉ V ∧ frequency c (k j) ≤ 1) ∧ n = i^8+i^8+3 ∧
        d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
    filter_upwards [hSoft _ hδ,hBounds] with i hs hB
    dsimp only
    intro n
    filter_upwards [hs n,hB n] with k hs' hB' σ hn
    rw [← hWave] at hn
    obtain ⟨hN,_,hE⟩ := hB' σ hn
    refine ⟨fun j => ⟨fun hj => ((hs' σ hn j).trans_le (min_le_left _ _)).not_ge hj.1,?_⟩,hN,hE⟩
    change c.length * ‖k j‖ ≤ 1
    rw [mul_comm]
    exact (le_div_iff₀ hlength).mp ((hs' σ hn j).le.trans (min_le_right _ _))
  refine ⟨a₀,ha₀,hV,K,μ,hμ,hTest, hIn.mono (fun _ h n => (h n).mono fun _ hk σ hn j =>
    ((hk σ hn).1 j).1),?_⟩
  simp only [hWave]
  exact sharpReturn_closing_rows_of_annularTests S w z L b hV K hTest hVband v
    (hRows.mono fun _ h => h.1) hIn

end QG.Scalar.Fields
