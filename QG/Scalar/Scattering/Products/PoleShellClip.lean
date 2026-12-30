import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailVacuum
import QG.Scalar.Scattering.Products.SingleRange

/-! Exact tail-vacuum and free-energy cutoffs for annular one-particle inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson QG.Scalar.Fields

/-- A single supported in a positive annulus is fixed by a later-colour vacuum
projection and by a finite free-energy projection. -/
theorem poleShell_clip {c : Constants} {x : Realized c}
    (p : Packets x) (S : Sectors x.H) (hFS : x.F = S.fock c.hbar)
    (d : ℕ) (J : ℕ → ℝ) (i : Fin 2) {B a b : ℝ}
    (hB : 0 < B) (ha : 0 < a) {g : Amp} (hg : Amplitude g)
    (hb : inBand a b g) :
    (∃ M, wickVertexDyadic_colourTailVacuum S d J i.val M (p.single g) = p.single g) ∧
    ∃ j : ℕ, (S.fock c.hbar).energy.P (Iic (B * ((j : ℝ) + 1))) (p.single g) = p.single g := by
  have hNumber : (S.fock c.hbar).number.P {1} (p.single g) = p.single g := by
    rw [← hFS]
    exact (single_range p _).2 ⟨g, hg, rfl⟩
  have hEval : MeasurePreserving (fun k : Shell 1 => k 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have hWave : S.wave 1 (p.single g) =ᵐ[volume] oneBody g := by
    simpa only [hFS, Sectors.fock] using single_wave p hg
  have hSupport : ∀ᵐ k : Shell 1 ∂volume,
      ‖k 0‖ ∈ Icc a b ∨ S.wave 1 (p.single g) k = 0 := by
    filter_upwards [hWave, hEval.quasiMeasurePreserving.ae hb] with k hWave hBand
    by_cases hk : ‖k 0‖ ∈ Icc a b
    · exact Or.inl hk
    · refine Or.inr ?_
      rw [hWave]
      funext l
      simp only [oneBody, hBand hk, Pi.zero_apply]
  have hProjection {Y : Type} [MeasurableSpace Y]
      (A : ShellObservable Y) {E : Set Y} (hE : MeasurableSet E)
      (hBand : ∀ k : Shell 1, ‖k 0‖ ∈ Icc a b → A.value 1 k ∈ E) :
      (A.spectral S).P E (p.single g) = p.single g := by
    apply S.ext
    intro n
    have hEvent := A.spectral_event S E hE n (p.single g)
    by_cases hn : n = 1
    · subst n
      filter_upwards [hEvent, hSupport] with k hk hSupport
      rw [hk]
      rcases hSupport with h | h
      · exact ite_eq_left (hBand k h)
      · rw [h, ite_self]
    · have hCount := (S.fock c.hbar).count {1} (measurableSet_singleton 1) n (p.single g)
      filter_upwards [hEvent, hCount] with k hk hCount
      rw [hNumber] at hCount
      have hZero : S.wave n (p.single g) k = 0 := by
        simpa only [Sectors.fock, mem_singleton_iff, Nat.cast_eq_one, ite_eq_right hn] using hCount
      rw [hk, hZero, ite_self]
  constructor
  · have hRadius : Tendsto (fun M : ℕ => 6 / (2 : ℝ)^M) atTop (𝓝 0) := by
      simp only [div_eq_mul_inv, ← inv_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)).const_mul (6 : ℝ)
    obtain ⟨M, hM⟩ := (hRadius.eventually_lt_const ha).exists
    refine ⟨M, ?_⟩
    let tail := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J i.val M}
    have hTail : MeasurableSet tail :=
      (wickVertexDyadic_colourTailRadii_measurable d J i.val M).preimage continuous_norm.measurable
    change ((relativeEntry_countBandNumber tail hTail).spectral S).P (Iio 1) (p.single g) = _
    apply hProjection _ measurableSet_Iio
    intro k hk
    have hOutside : k 0 ∉ tail := by
      intro hIn
      obtain ⟨n, hn⟩ := mem_iUnion.mp
        (show ‖k 0‖ ∈ wickVertexDyadic_colourTailRadii d J i.val M from hIn)
      split at hn
      · rename_i hStage
        have hUpper : ‖k 0‖ ≤ 6 / (2 : ℝ)^M :=
          hn.2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (hStage.1.trans (Nat.sqrt_le_self _))))
        exact (not_lt_of_ge hk.1) (hUpper.trans_lt hM)
      · exact hn.elim
    simp [relativeEntry_countBandNumber, hOutside]
  · obtain ⟨j, hj⟩ := exists_nat_gt (c.hbar * b / B)
    have hj' : c.hbar * b ≤ B * (j : ℝ) := by
      rw [mul_comm B]
      exact ((div_lt_iff₀ hB).mp hj).le
    have hEnergy : c.hbar * b ≤ B * ((j : ℝ) + 1) :=
      hj'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hB.le)
    refine ⟨j, ?_⟩
    rw [(S.fock c.hbar).totalEnergy _ measurableSet_Iic]
    apply hProjection (ShellObservable.charge c.hbar) (measurableSet_Iic.preimage measurable_fst)
    intro k hk
    change (freeTotal c.hbar k).1 ≤ B * ((j : ℝ) + 1)
    rw [freeTotal_time, Fin.sum_univ_one]
    exact (mul_le_mul_of_nonneg_left hk.2 c.quantum.le).trans hEnergy

end QG.Scalar.Scattering
