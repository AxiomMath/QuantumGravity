import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

/-! Homogeneous energy commutators and signed flow bounds for the literal
physical colour groups. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- The clipped half-count realizes the translated form's annular mass. -/
theorem wickVertexDyadic_clippedCountWeight_norm {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 0 < ℓ) (u : H.E) :
    ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D u‖ =
      Real.sqrt (wickVertexDyadic_annularMass S (wickVertexDyadic_annulus_measurable r ℓ)
        ((S.fock ħ).energy.P (Iic D) u)) := by
  apply wickVertexDyadic_annularWeight_norm S hħ.le (by positivity)
  intro k hk
  exact (show ħ * (1/(24*r*ℓ)) ≤ ħ * ‖k‖ from
    mul_le_mul_of_nonneg_left hk.1 hħ.le).trans_eq' (by ring)

private theorem wickVertexDyadic_dyadicEnergyPrice {q : ℕ} {ħ r ℓ C₁ K cap B : ℝ}
    (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K)
    (hB : ℓ^(123+q) * Real.sqrt (cap+1) / r ≤ B) :
    let w := 2*(C₁/r)
    let e := ħ/(24*r*ℓ)
    let δ := K * ℓ^120 * r⁻¹ * Real.sqrt (cap+1)
    let α := 48*C₁/ħ
    12 * δ * (q : ℝ) * w * (ℓ/e) * (1+2*w/e)^(q+1) ≤
      (12*K*(q : ℝ)*α*(1+2*α)^(q+1)) * B := by
  intro w e δ α
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hRatio : w/e = α*ℓ := by dsimp [w, e, α]; field_simp; ring
  have hProd : w*(ℓ/e) = α*ℓ^2 := by
    calc
      w*(ℓ/e) = (w/e)*ℓ := by ring
      _ = α*ℓ^2 := by rw [hRatio]; ring
  have hBase : 1+2*w/e ≤ (1+2*α)*ℓ := by
    rw [mul_div_assoc, hRatio]
    nlinarith only [hℓ]
  have hPos : 0 ≤ 1+2*w/e := by dsimp [w, e]; positivity
  have hPow := pow_le_pow_left₀ hPos hBase (q+1)
  calc
    _ ≤ 12 * δ * (q : ℝ) * (w*(ℓ/e)) * (((1+2*α)*ℓ)^(q+1)) := by
      rw [mul_assoc (12 * δ * (q : ℝ))]
      exact mul_le_mul_of_nonneg_left hPow (by dsimp [δ, w, e]; positivity)
    _ = (12*K*(q : ℝ)*α*(1+2*α)^(q+1)) * (ℓ^(123+q)*Real.sqrt (cap+1)/r) := by
      rw [hProd, mul_pow]
      have hh : ℓ^(123+q) = ℓ^120 * ℓ^2 * ℓ^(q+1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hh]
      dsimp only [δ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- A common bound on the dyadic prices controls every finite colour
sum, uniformly in the energy clip and in the graph cutoff. -/
theorem wickVertexDyadic_energyRelative_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ) (s : Finset ℕ)
      (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
      {D B : ℝ}, 0 ≤ D → 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n ∈ s, 1 ≤ ℓ n) →
    (∀ n ∈ s, ∀ t ∈ I n, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n ∈ s, ℓ n^(123+q) * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → Op H),
    (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n)
      S (cap n) (F n) D u v) →
    ∀ {p L : ℝ}, 0 ≤ p → p ≤ (q : ℝ) → 0 < L → ∀ y : H.E,
    let A := ∑ n ∈ s, wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U n + (U n).adjoint)
    let G := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut p L)
    ‖G (A y) - A (G y)‖ ≤ (K*B) * ‖G y‖ := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let α := 48*C₁/c.hbar
  let K' := 12*K*(q : ℝ)*α*(1+2*α)^(q+1)
  have hα : 0 ≤ α := by dsimp [α]; positivity [c.quantum]
  have hK' : 0 ≤ K' := by unfold K'; positivity
  refine ⟨288*K', by positivity, ?_⟩
  intro H S d ℓ s I cap F D B hD hB₀ r hℓ hI hF hB U hU p L hp hq hL y A G
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let T (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U n + (U n).adjoint)
  let X (n : ℕ) := wickVertexDyadic_energyWeight S c.hbar (r n) (ℓ n)
  have hBessel (v : H.E) : ∑ n ∈ s, ‖X n v‖^2 ≤ 288 * ‖v‖^2 := by
    let ℓ' (n : ℕ) := if n ∈ s then ℓ n else 1
    have hℓ' (n : ℕ) : 0 < ℓ' n := by
      by_cases hn : n ∈ s
      · simpa only [ℓ', ite_eq_left hn] using (zero_lt_one.trans_le (hℓ n hn))
      · simp [ℓ', hn]
    refine (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)).trans
      (wickVertexDyadic_energyWeight_bessel S d ℓ' hℓ' c.hbar c.quantum.le s v)
    simp only [X, ℓ', ite_eq_left hn, r]
  have hSum := wickVertexDyadic_relativeSum s T X G (mul_nonneg hK' hB₀)
    (by norm_num : (0 : ℝ) ≤ 288) hBessel ?_ y
  · simpa only [A, T, mul_right_comm K' B (288 : ℝ), mul_comm K' (288 : ℝ)] using hSum
  · intro n hn x v
    have hℓ₀ : 0 < ℓ n := zero_lt_one.trans_le (hℓ n hn)
    let δ := K * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((cap n : ℝ)+1)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hE : 0 < C₁/r n := div_pos hC₁ (hr n)
    have hSq : 0 < C₂/(r n)^2 := div_pos hC₂ (by positivity)
    have hForm (x v : H.E) : ‖⟪x,T n v⟫_ℂ‖ ≤ δ *
        (‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D x‖ *
          ‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D v‖) := by
      rw [wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) hℓ₀,
        wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) hℓ₀]
      exact hBound (hr n) (hℓ n hn) (I n) (hI n hn) S hD (cap n) (F n) (hF n)
        (U n) (hU n) _ _ x v
    exact (wickVertexDyadic_energyRelative_shell S c.quantum (hr n) (hℓ n hn) hD
      (mul_pos (by norm_num) hE) (T n) hδ hForm
      (wickVertexShellOrdered_transfer S c.hbar hE hSq
        (wickVertexDyadic_physicalSymmetry S (U n + (U n).adjoint))).1
      hp hL q hq x v).trans (mul_le_mul_of_nonneg_right
        (wickVertexDyadic_dyadicEnergyPrice c.quantum (hr n) (hℓ n hn) hC₁.le hK (hB n hn))
        (by positivity))

/-- Apply the exact homogeneous energy graph bound to the full physical
group, for either colour and every signed time. -/
theorem wickVertexDyadic_physicalColour_energyGraph {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) {d : ℕ} (_hd : 25 ≤ d) (J : ℕ → ℝ)
    (_hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (_hF : ∀ n a, |F n a| ≤ 1) (_hCap : ∀ n a, cap n < a → F n a = 0)
    (i : Fin 2) {B : ℝ}, 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ n, ℓ n^(123+q) * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∃ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) ∧
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
        wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
      ∃ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (G : Spectrum H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) ∧
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) ∧
        (∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) ∧
        ∀ {p : ℝ}, 0 ≤ p → p ≤ (q : ℝ) → ∀ (t : ℝ) {u w : H.E},
          let E := (S.fock c.hbar).energy
          let a (x : ℝ) : ℂ := (|x|^p : ℝ)
          Graph (E.mult a) u w →
          ∃ z, Graph (E.mult a) (V t u) z ∧ ‖z‖ ≤ Real.exp ((K*B)*|t|) * ‖w‖ := by
  have hc₁ : 0 < C₁ := (mul_pos (by norm_num) c.quantum).trans_le hC₁
  have hc₂ : 0 < C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le hC₂
  obtain ⟨K, hK, hPre⟩ := wickVertexDyadic_energyRelative_prefix C c R hρ hρ₀ hρ₁ hc₁ hc₂ q
  refine ⟨K*c.hbar⁻¹, by positivity [c.quantum], ?_⟩
  intro H S d hd J hJ I cap F hF hCap i B hB r ℓ D hI hCover hPrice
  obtain ⟨U, hU, W, V, G, hW, _, _, hG, _, hV, _, _⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd J hJ I cap F hF hCap hC₁ hC₂ i
      hI hCover
  refine ⟨U, hU, ?_⟩
  intro A
  refine ⟨W, V, G, hW, hV, hG, ?_⟩
  intro p hp hq t u w E a hu
  have hSelf (M j : ℕ) : IsSelfAdjoint (A M j) := by
    unfold A
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (C₁/r n) (C₂/(r n)^2) _ ?_
    change star (U j n + star (U j n)) = U j n + star (U j n)
    rw [star_add, star_star, add_comm]
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have h₁ : 1 ≤ J n := by linarith [(hJ n).1]
    have h₂ := Real.log_nonneg (show 1 ≤ 1 + Real.log (J n) by
      linarith [Real.log_nonneg h₁])
    dsimp [ℓ, wickVertexDyadicStageLength]
    linarith
  let g (m : ℕ) := wickVertexDyadic_homogeneousCut p ((m : ℝ)+1)
  have hg (m : ℕ) : IsBoundedBorel (g m) := by
    simpa only [g, max_eq_right (by positivity : (0 : ℝ) ≤ (m : ℝ)+1)] using
      wickVertexDyadic_homogeneousCut_borel hp ((m : ℝ)+1)
  have ha : Measurable a :=
    Complex.continuous_ofReal.measurable.comp ((Real.continuous_rpow_const hp).comp
      continuous_abs).measurable
  have hDom (v : H.E) (m : ℕ) : ∀ᵐ x ∂E.law v, ‖g m x‖ ≤ ‖a x‖ := by
    apply Eventually.of_forall
    intro x
    have hx : 0 ≤ |x|^p := Real.rpow_nonneg (abs_nonneg _) _
    change ‖((min (|x|^p) ((m : ℝ)+1) : ℝ) : ℂ)‖ ≤ ‖((|x|^p : ℝ) : ℂ)‖
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_min hx (by positivity)),
      Real.norm_of_nonneg hx]
    exact min_le_left _ _
  have hLim (v : H.E) : ∀ᵐ x ∂E.law v, Tendsto (fun m => g m x) atTop (𝓝 (a x)) := by
    apply Eventually.of_forall
    intro x
    obtain ⟨m, hm⟩ := exists_nat_gt (|x|^p)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [g, wickVertexDyadic_homogeneousCut, a, min_eq_left (show |x|^p ≤ (n : ℝ)+1 by linarith)]
  apply wickVertexDyadic_graph_of_cutoffBound E ha g hg hDom hLim (V t)
    (Real.exp_nonneg _) ?_ hu
  intro v m
  have hComm (M j : ℕ) (z : H.E) :
      ‖E.bounded (g m) (A M j z) - A M j (E.bounded (g m) z)‖ ≤ (K*B) * ‖E.bounded (g m) z‖ :=
    hPre S d ℓ (wickVertexDyadic_colourBlockPrefix d i M) I cap F
      (by dsimp [D]; positivity) hB (fun n _ => hℓ n) (fun n _ => hI n) hF
      (fun n _ => hPrice n) (U j) (hU j) hp hq (by positivity) z
  have hTime (s : ℝ) : (-c.hbar⁻¹)*s = -s/c.hbar := by rw [div_eq_mul_inv]; ring
  have hV' (s : ℝ) (v : H.E) : Tendsto (fun M => W M ((-c.hbar⁻¹)*s) v) atTop (𝓝 (V s v)) := by
    rw [hTime]
    exact (hV v).tendsto_at s
  simpa only [abs_neg, abs_of_nonneg (inv_nonneg.mpr c.quantum.le), mul_right_comm K B c.hbar⁻¹]
    using wickVertexDyadic_colourFlow_cutoffBound A hSelf (E.bounded (g m)) hComm W V
      (-c.hbar⁻¹) hW hV' t v

end QG.Scalar.Fields
