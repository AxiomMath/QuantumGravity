import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyColour
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberRelative

/-! Number graph bounds for the same signed physical colour groups. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- Every literal finite-colour prefix has a relative number commutator
with the Bessel price of the normalized number weights. -/
theorem wickVertexDyadic_numberRelative_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ) (s : Finset ℕ)
      (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
      {D B : ℝ}, 0 ≤ D → 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n ∈ s, 1 ≤ ℓ n) →
    (∀ n ∈ s, ∀ t ∈ I n, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n ∈ s, ℓ n^121 * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → Op H),
    (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n)
      S (cap n) (F n) D u v) →
    ∀ (wE wSq : ℕ → ℝ) {p L : ℝ}, 0 ≤ p → p ≤ (q : ℝ) → 0 < L → ∀ y : H.E,
    let A := ∑ n ∈ s, wickVertexDyadic_projectedShell S c.hbar (wE n) (wSq n)
      (U n + (U n).adjoint)
    let G := (S.fock c.hbar).number.bounded (fun z => wickVertexDyadic_homogeneousCut p L (1+|z|))
    ‖G (A y) - A (G y)‖ ≤ (K*B) * ‖G y‖ := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let K' := 8*K*(q : ℝ)*2^q
  have hK' : 0 ≤ K' := by unfold K'; positivity
  refine ⟨288*K', by positivity, ?_⟩
  intro H S d ℓ s I cap F D B hD hB₀ r hℓ hI hF hB U hU wE wSq p L hp hq hL y A G
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let T (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (wE n) (wSq n) (U n + (U n).adjoint)
  let Y (n : ℕ) := wickVertexDyadic_numberWeight S (r n) (ℓ n)
  have hBessel (v : H.E) : ∑ n ∈ s, ‖Y n v‖^2 ≤ 288 * ‖v‖^2 := by
    let ℓ' (n : ℕ) := if n ∈ s then ℓ n else 1
    have hℓ' (n : ℕ) : 0 < ℓ' n := by
      by_cases hn : n ∈ s
      · simpa only [ℓ', ite_eq_left hn] using (zero_lt_one.trans_le (hℓ n hn))
      · simp [ℓ', hn]
    refine (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)).trans
      (wickVertexDyadic_numberOverlap_norm S d ℓ' hℓ' s v)
    simp only [Y, ℓ', ite_eq_left hn, r, wickVertexDyadic_numberWeight]
  have hSum := wickVertexDyadic_relativeSum s T Y G (mul_nonneg hK' hB₀)
    (by norm_num : (0 : ℝ) ≤ 288) hBessel ?_ y
  · simpa only [A, T, mul_right_comm K' B (288 : ℝ), mul_comm K' (288 : ℝ)] using hSum
  · intro n hn x v
    have hℓ₀ : 0 < ℓ n := zero_lt_one.trans_le (hℓ n hn)
    let δ := K * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((cap n : ℝ)+1)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hForm (x v : H.E) : ‖⟪x,T n v⟫_ℂ‖ ≤ δ *
        (‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D x‖ *
          ‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D v‖) := by
      rw [wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) hℓ₀,
        wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) hℓ₀]
      exact hBound (hr n) (hℓ n hn) (I n) (hI n hn) S hD (cap n) (F n) (hF n)
        (U n) (hU n) _ _ x v
    have hLocal := wickVertexDyadic_numberRelative_shell S c.quantum (hr n) (hℓ n hn)
      (T n) hδ hForm (fun a b hab => wickVertexDyadic_projectedWindow_nonadjacent
        C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) D (wE n) (wSq n) (U n) (hU n)
        (fun ⟨m, hm⟩ => hab (by omega))) hp hL q hq x v
    refine hLocal.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ = K' * (ℓ n^121 * Real.sqrt ((cap n : ℝ)+1)/r n) := by
        rw [show (121 : ℕ) = 120+1 by norm_num, pow_succ]
        unfold K' δ
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB n hn) hK'

/-- The exact number spectrum of the physical Fock realization is
nonnegative, including the vacuum's zero eigenvalue. -/
theorem wickVertexDyadic_number_nonnegative {H : Hilbert} (S : Sectors H) (ħ : ℝ) :
    (S.fock ħ).number.nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [ShellObservable.number.spectral_event S _ measurableSet_Iio n v,
    S.wave_smul n (0 : ℂ) v] with k hk hZero
  have hn : ¬(n : ℝ) < 0 := not_lt.mpr (Nat.cast_nonneg _)
  have hg : S.wave n (0 : H.E) k = 0 := by simpa only [zero_smul, Pi.zero_apply] using hZero
  exact (hk.trans (ite_eq_right hn)).trans hg.symm

/-- Either physical colour group, using its literal energy-window and
prefix limits, preserves the exact maximal graph of one plus number. -/
theorem wickVertexDyadic_physicalColour_numberGraph {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ)
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (D : ℕ → ℝ) (_hD : ∀ j, 0 ≤ D j) (i : Fin 2)
    (wE wSq : ℕ → ℝ) {B : ℝ}, 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n, 1 ≤ ℓ n) →
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n, ℓ n^121 * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → ℕ → Op H),
    (∀ j n u v, ⟪u, U j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
      wickVertexDyadic_projectedShell S c.hbar (wE n) (wSq n) (U j n + (U j n).adjoint)
    ∀ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H),
    (∀ M (t : ℝ) (u : H.E), Tendsto
      (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
    (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
    ∀ {p : ℝ}, 0 ≤ p → p ≤ (q : ℝ) → ∀ (t : ℝ) {u w : H.E},
      let N := (S.fock c.hbar).number
      Graph (N.power p) u w →
      N.graphBound p (V t u) (Real.exp ((K*B)*|t|) * ‖w‖) := by
  obtain ⟨K, hK, hPre⟩ := wickVertexDyadic_numberRelative_prefix C c R hρ hρ₀ hρ₁ q
  refine ⟨K*c.hbar⁻¹, by positivity [c.quantum], ?_⟩
  intro H S d ℓ I cap F D hD i wE wSq B hB r hℓ hI hF hPrice U hU A W V hW hV p hp hq t u w N hu
  have hSelf (M j : ℕ) : IsSelfAdjoint (A M j) := by
    unfold A
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (wE n) (wSq n) _ ?_
    change star (U j n + star (U j n)) = U j n + star (U j n)
    rw [star_add, star_star, add_comm]
  have hComm (M j k : ℕ) (hk : 0 < k) (z : H.E) :
      let G := displacementPowerCut N p k
      ‖G (A M j z) - A M j (G z)‖ ≤ K*B*‖G z‖ := by
    have hCut : displacementPowerCut N p k =
        N.bounded (fun z => wickVertexDyadic_homogeneousCut p k (1+|z|)) := by
      unfold displacementPowerCut
      apply congrArg N.bounded
      funext z
      simp only [displacementCutSymbol, wickVertexDyadic_homogeneousCut,
        abs_of_nonneg (by positivity : 0 ≤ 1+|z|)]
    simp only [hCut]
    exact hPre S d ℓ (wickVertexDyadic_colourBlockPrefix d i M) I cap F (hD j) hB
      (fun n _ => hℓ n) (fun n _ => hI n) hF (fun n _ => hPrice n) (U j) (hU j) wE wSq
      hp hq (Nat.cast_pos.mpr hk) z
  have hTime (s : ℝ) : (-c.hbar⁻¹)*s = -s/c.hbar := by rw [div_eq_mul_inv]; ring
  have hV' (s : ℝ) (v : H.E) : Tendsto (fun M => W M ((-c.hbar⁻¹)*s) v) atTop (𝓝 (V s v)) := by
    rw [hTime]
    exact (hV v).tendsto_at s
  simpa only [abs_neg, abs_of_nonneg (inv_nonneg.mpr c.quantum.le), mul_right_comm K B c.hbar⁻¹]
    using wickVertexDyadic_colourFlow_powerBound N (wickVertexDyadic_number_nonnegative S c.hbar)
      hp A hSelf hComm W V (-c.hbar⁻¹) hW hV' t hu

end QG.Scalar.Fields
