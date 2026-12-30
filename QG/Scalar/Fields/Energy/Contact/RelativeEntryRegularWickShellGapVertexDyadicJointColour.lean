import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicMixedRelative

/-! The product energy-number cutoff on the literal physical colours. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private wickVertexDyadic_dyadicEnergyPrice from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyColour

set_option maxHeartbeats 1000000 in
/-- The product cutoff has a uniform relative commutator on each literal
finite colour sum. The mixed term uses the unchanged energy-transfer
band of the relative number commutator. -/
theorem wickVertexDyadic_jointRelative_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (qE qN : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ) (s : Finset ℕ)
      (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
      {D B : ℝ}, 0 ≤ D → 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n ∈ s, 1 ≤ ℓ n) →
    (∀ n ∈ s, ∀ t ∈ I n, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n ∈ s, ℓ n^(123+qE) * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → Op H),
    (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n)
      S (cap n) (F n) D u v) →
    ∀ {pE pN LE LN : ℝ}, 0 ≤ pE → pE ≤ (qE : ℝ) → 0 < LE →
      0 ≤ pN → pN ≤ (qN : ℝ) → 0 < LN → ∀ y : H.E,
    let A := ∑ n ∈ s, wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U n + (U n).adjoint)
    let GE := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut pE LE)
    let GN := (S.fock c.hbar).number.bounded (fun z => wickVertexDyadic_homogeneousCut pN LN (1+|z|))
    let G := GE.comp GN
    ‖G (A y) - A (G y)‖ ≤ (K*B) * ‖G y‖ := by
  obtain ⟨KE, hKE, hEnergy⟩ := wickVertexDyadic_energyRelative_prefix C c R hρ hρ₀ hρ₁ hC₁ hC₂ qE
  obtain ⟨KN, hKN, hNumber⟩ := wickVertexDyadic_numberRelative_prefix C c R hρ hρ₀ hρ₁ qN
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let KM := 8*K*(qN : ℝ)*2^qN
  let α := 48*C₁/c.hbar
  let KM' := 12*KM*(qE : ℝ)*α*(1+2*α)^(qE+1)
  have hα : 0 ≤ α := by dsimp [α]; positivity [c.quantum]
  have hKM : 0 ≤ KM := by dsimp [KM]; positivity
  have hKM' : 0 ≤ KM' := by dsimp [KM']; positivity
  refine ⟨KE+KN+288*KM', by positivity, ?_⟩
  intro H S d ℓ s I cap F D B hD hB₀ r hℓ hI hF hB U hU pE pN LE LN hpE hqE hLE
    hpN hqN hLN y A GE GN G
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let T (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U n + (U n).adjoint)
  let X (n : ℕ) := wickVertexDyadic_energyWeight S c.hbar (r n) (ℓ n)
  let E := (S.fock c.hbar).energy
  have hZ (n : ℕ) (hn : n ∈ s) :
      ∃ Z : Op H, (∀ v : H.E, Z (GN v) = GN (T n v) - T n (GN v)) ∧
        ∀ x v : H.E, ‖⟪x,GE (Z v) - Z (GE v)⟫_ℂ‖ ≤ KM'*B *
          (‖X n x‖ * ‖X n (GE v)‖) := by
    have hℓ₀ : 0 < ℓ n := zero_lt_one.trans_le (hℓ n hn)
    let δ := K * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((cap n : ℝ)+1)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hE : 0 < C₁/r n := div_pos hC₁ (hr n)
    have hSq : 0 < C₂/(r n)^2 := div_pos hC₂ (by positivity)
    let W := wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D
    have hForm (x v : H.E) : ‖⟪x,T n v⟫_ℂ‖ ≤ δ * (‖W x‖ * ‖W v‖) := by
      dsimp only [W]
      rw [wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) hℓ₀,
        wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) hℓ₀]
      exact hBound (hr n) (hℓ n hn) (I n) (hI n hn) S hD (cap n) (F n) (hF n)
        (U n) (hU n) _ _ x v
    obtain ⟨Z, hZ, hPrice, hTransfer⟩ :=
      wickVertexDyadic_numberRelative_native S c.quantum (hr n) (hℓ n hn) (T n) hδ hForm
        (fun a b hab => wickVertexDyadic_projectedWindow_nonadjacent
          C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) D _ _ (U n) (hU n)
          (fun ⟨m, hm⟩ => hab (by omega)))
        (wickVertexShellOrdered_transfer S c.hbar hE hSq
          (wickVertexDyadic_physicalSymmetry S (U n + (U n).adjoint))).1
        hpN hLN qN hqN
    refine ⟨Z, hZ, fun x v => ?_⟩
    have hZPrice (x v : H.E) : ‖⟪x,Z v⟫_ℂ‖ ≤
        (KM * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((cap n : ℝ)+1)) * (‖W x‖ * ‖W v‖) := by
      refine (hPrice x v).trans_eq ?_
      dsimp [δ, KM]
      ring
    exact (wickVertexDyadic_energyRelative_shell S c.quantum (hr n) (hℓ n hn) hD
      (mul_pos (by norm_num) hE) Z (by positivity) hZPrice hTransfer hpE hLE qE hqE x v).trans
      (mul_le_mul_of_nonneg_right
        (wickVertexDyadic_dyadicEnergyPrice c.quantum (hr n) (hℓ n hn) hC₁.le hKM (hB n hn))
        (by positivity))
  have hChoose (n : ℕ) :
      ∃ Z : Op H, n ∈ s → (∀ v : H.E, Z (GN v) = GN (T n v) - T n (GN v)) ∧
        ∀ x v : H.E, ‖⟪x,GE (Z v) - Z (GE v)⟫_ℂ‖ ≤ KM'*B *
          (‖X n x‖ * ‖X n (GE v)‖) := by
    by_cases hn : n ∈ s
    · obtain ⟨Z, hZ, hPrice⟩ := hZ n hn
      exact ⟨Z, fun _ => ⟨hZ,hPrice⟩⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose Z hZ' using hChoose
  let A' := ∑ n ∈ s, Z n
  have hZSum (v : H.E) : A' (GN v) = GN (A v) - A (GN v) := by
    simp only [A', A, ← show T = (fun n => wickVertexDyadic_projectedShell S c.hbar
      (C₁/r n) (C₂/(r n)^2) (U n + (U n).adjoint)) from rfl, sum_apply, map_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n hn => (hZ' n hn).1 v
  have hBessel (v : H.E) : ∑ n ∈ s, ‖X n v‖^2 ≤ 288 * ‖v‖^2 := by
    let ℓ' (n : ℕ) := if n ∈ s then ℓ n else 1
    have hℓ' (n : ℕ) : 0 < ℓ' n := by
      by_cases hn : n ∈ s
      · simpa only [ℓ', ite_eq_left hn] using (zero_lt_one.trans_le (hℓ n hn))
      · simp [ℓ', hn]
    refine (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)).trans
      (wickVertexDyadic_energyWeight_bessel S d ℓ' hℓ' c.hbar c.quantum.le s v)
    simp only [X, ℓ', ite_eq_left hn, r]
  have hMixed : ‖GE (A' (GN y)) - A' (GE (GN y))‖ ≤ (KM'*B*288)*‖GE (GN y)‖ :=
    wickVertexDyadic_relativeSum s Z X GE (mul_nonneg hKM' hB₀) (by norm_num) hBessel
      (fun n hn => (hZ' n hn).2) (GN y)
  have h₁ : ‖GE (A (GN y)) - A (GE (GN y))‖ ≤ KE*B*‖GE (GN y)‖ :=
    hEnergy S d ℓ s I cap F hD hB₀ hℓ hI hF hB U hU hpE hqE hLE (GN y)
  have hLower (n : ℕ) (hn : n ∈ s) : ℓ n^121 * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (hr n).le).trans (hB n hn)
    exact pow_le_pow_right₀ (hℓ n hn) (by omega)
  have h₂ : ‖GN (A (GE y)) - A (GN (GE y))‖ ≤ KN*B*‖GN (GE y)‖ :=
    hNumber S d ℓ s I cap F hD hB₀ hℓ hI hF hLower U hU (fun n => C₁/r n)
      (fun n => C₂/(r n)^2) hpN hqN hLN (GE y)
  have hgE : IsBoundedBorel (wickVertexDyadic_homogeneousCut pE LE) := by
    simpa only [max_eq_right hLE.le] using wickVertexDyadic_homogeneousCut_borel hpE LE
  have hgN : IsBoundedBorel (fun z : ℝ => wickVertexDyadic_homogeneousCut pN LN (1+|z|)) := by
    obtain ⟨hMeas, k, hk⟩ := wickVertexDyadic_homogeneousCut_borel hpN LN
    rw [max_eq_right hLN.le] at hMeas hk
    exact ⟨hMeas.comp (measurable_const.add continuous_abs.measurable), k, fun z => hk (1+|z|)⟩
  have hCom (v : H.E) : GN (GE v) = GE (GN v) :=
    wickVertexDyadic_energyShell_commute S c.hbar ShellObservable.number hgN hgE v
  have hEq : G (A y) - A (G y) =
      (GE (A (GN y)) - A (GE (GN y))) + (GN (A (GE y)) - A (GN (GE y))) +
        (GE (A' (GN y)) - A' (GE (GN y))) := by
    change GE (GN (A y)) - A (GE (GN y)) = _
    rw [← hCom y, hZSum, hZSum, map_sub]
    abel
  rw [hCom] at h₂
  rw [hEq, hCom y]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    hMixed).trans_eq (by change _ = ((KE+KN+288*KM')*B) * ‖GE (GN y)‖; ring))

end QG.Scalar.Fields
