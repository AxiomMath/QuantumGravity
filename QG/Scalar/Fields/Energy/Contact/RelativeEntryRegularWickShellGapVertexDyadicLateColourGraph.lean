import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicJointGraph
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAppliedGraph
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicGraphStage

/-! Late-stage graph and applied bounds on the original physical groups. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option maxHeartbeats 900000 in
/-- A single sufficiently late start works uniformly for both physical
colours, all admissible stages and occupancy caps, and all signed times.
Both estimates are attached to the literal strong-limit group. -/
theorem wickVertexDyadic_latePhysicalColour_graphs {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂) (qE qN : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ j₀ : ℝ, 3 ≤ j₀ ∧
    ∀ {H : Hilbert} (S : Sectors H) {d : ℕ} (_hd : 25 ≤ d) (J : ℕ → ℝ)
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (i : Fin 2),
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    (∀ n, j₀ ≤ J n ∧ J n ≤ 1+Real.log (1+r n)) →
    (∀ n, cap n ≤ 2*⌊(r n)^2*(J n)^(-1/8 : ℝ)⌋₊) →
    (∀ n a, |F n a| ≤ 1) → (∀ n a, cap n < a → F n a = 0) →
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) ∧
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
        wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
      ∃ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (G : Spectrum H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) ∧
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) ∧
        (∀ s t (u : H.E), V s (V t u) = V (s+t) u) ∧
        (∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) ∧
        (∀ {pE pN : ℝ}, 0 ≤ pE → pE ≤ (qE : ℝ) → 0 ≤ pN → pN ≤ (qN : ℝ) →
          ∀ (t : ℝ) {u w : H.E},
          let T := ((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
            (wickVertexDyadic_jointSymbol pE pN)
          Graph T u w → ∃ z, Graph T (V t u) z ∧ ‖z‖ ≤ Real.exp (η*|t|) * ‖w‖) ∧
        ∀ (t : ℝ) {u w : H.E},
          let E := (S.fock c.hbar).energy
          Graph E.operator u w →
          ∃ z, Graph E.operator (V t u) z ∧ ‖z-V t w‖ ≤ (Real.exp (η*|t|)-1) * ‖w‖ := by
  have hc₁ : 0 < C₁ := (mul_pos (by norm_num) c.quantum).trans_le hC₁
  have hc₂ : 0 < C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le hC₂
  obtain ⟨KJ, hKJ, hJoint⟩ := wickVertexDyadic_physicalColour_jointGraph C c R hρ hρ₀ hρ₁ hc₁ hc₂ qE qN
  obtain ⟨KA, hKA, hApplied⟩ := wickVertexDyadic_physicalColour_appliedEnergy C c R hρ hρ₀ hρ₁ hc₁ hc₂
  let K := max 1 (KJ+KA)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let B := η/K
  have hB : 0 ≤ B := (div_pos hη hK).le
  have hJRate : KJ*B ≤ η := by
    calc
      _ ≤ K*B := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hKA).trans (le_max_right _ _)) hB
      _ = _ := mul_div_cancel₀ _ hK.ne'
  have hARate : KA*B ≤ η := by
    calc
      _ ≤ K*B := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hKJ).trans (le_max_right _ _)) hB
      _ = _ := mul_div_cancel₀ _ hK.ne'
  let m := max (123+qE) 124
  obtain ⟨j₀, hj₀, hStage⟩ := wickVertexDyadic_graphStage_uniform m (div_pos hη hK)
  refine ⟨j₀, hj₀, ?_⟩
  intro H S d hd J I cap F i r ℓ D hJ hCapSize hF hCap hI hCover
  have hJ' (n : ℕ) : 3 ≤ J n ∧ J n ≤ 1+Real.log (1+r n) :=
    ⟨hj₀.trans (hJ n).1, (hJ n).2⟩
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ' n).1])
    have h := Real.log_nonneg (show 1 ≤ 1+Real.log (J n) by linarith)
    dsimp [ℓ, wickVertexDyadicStageLength]
    linarith
  have hr (n : ℕ) : 2 ≤ r n := by
    simpa only [r, pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 1 ≤ d+n))
  have hD (j : ℕ) : 0 ≤ D j := by dsimp [D]; positivity
  have hPrice (a : ℕ) (ha : a ≤ m) (n : ℕ) :
      ℓ n^a * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B := by
    have hRn : 0 ≤ r n := (by norm_num : (0 : ℝ) ≤ 2).trans (hr n)
    have hjPos : 0 < J n := by linarith [(hJ' n).1]
    have hn := Nat.cast_le (α := ℝ).mpr (hCapSize n)
    push_cast at hn
    have hc : (cap n : ℝ) ≤ 2*(r n)^2*(J n)^(-1/8 : ℝ) := by
      refine hn.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (hℓ n) ha) (Real.sqrt_nonneg _)) hRn).trans ?_
    exact hStage (hr n) (hJ n).1 (hJ n).2 hc
  obtain ⟨U, hU, W, V, G, hW, hLaw, _, hG, _, hV, _, _⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd J hJ' I cap F hF hCap hC₁ hC₂ i hI hCover
  refine ⟨U, hU, ?_⟩
  intro A
  refine ⟨W, V, G, hW, hV, hLaw, hG, ?_, ?_⟩
  · intro pE pN hpE hqE hpN hqN t u w T hu
    obtain ⟨z, hz, hNorm⟩ := hJoint S d ℓ I cap F D hD i hB hℓ hI hF
      (hPrice _ (le_max_left _ _)) U hU W V hW hV hpE hqE hpN hqN t hu
    exact ⟨z, hz, hNorm.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJRate (abs_nonneg _))) (norm_nonneg _))⟩
  · intro t u w E hu
    obtain ⟨z, hz, hNorm⟩ := hApplied S d ℓ I cap F D hD i hB hℓ hI hF
      (hPrice _ (le_max_right _ _)) U hU W V hW hV t hu
    exact ⟨z, hz, hNorm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hARate (abs_nonneg _))) 1) (norm_nonneg _))⟩

/-- Graph costs add in the exponential for either ordering of the two
colour factors. -/
theorem wickVertexDyadic_orderedColour_graph {H : Hilbert} (T : PartialOp H)
    (U V : Unitary H H) (a b : ℝ)
    (hU : ∀ {x y : H.E}, Graph T x y →
      ∃ z, Graph T (U x) z ∧ ‖z‖ ≤ Real.exp a * ‖y‖)
    (hV : ∀ {x y : H.E}, Graph T x y →
      ∃ z, Graph T (V x) z ∧ ‖z‖ ≤ Real.exp b * ‖y‖)
    {u w : H.E} (hu : Graph T u w) :
    ∃ z, Graph T (V (U u)) z ∧ ‖z‖ ≤ Real.exp (a+b) * ‖w‖ := by
  obtain ⟨z₁, hz₁, hn₁⟩ := hU hu
  obtain ⟨z₂, hz₂, hn₂⟩ := hV hz₁
  refine ⟨z₂, hz₂, hn₂.trans ((mul_le_mul_of_nonneg_left hn₁ (Real.exp_nonneg b)).trans_eq ?_)⟩
  rw [Real.exp_add]
  ring

/-- The applied first-energy costs also add in the exponential, for
either ordering and in particular for the reverse signed product. -/
theorem wickVertexDyadic_orderedColour_applied {H : Hilbert} (E : Spectrum H)
    (U V : Unitary H H) {a b : ℝ} (hb : 0 ≤ b)
    (hU : ∀ {x y : H.E}, Graph E.operator x y →
      ∃ z, Graph E.operator (U x) z ∧ ‖z-U y‖ ≤ (Real.exp a-1)*‖y‖)
    (hV : ∀ {x y : H.E}, Graph E.operator x y →
      ∃ z, Graph E.operator (V x) z ∧ ‖z-V y‖ ≤ (Real.exp b-1)*‖y‖)
    {u w : H.E} (hu : Graph E.operator u w) :
    ∃ z, Graph E.operator (V (U u)) z ∧ ‖z-V (U w)‖ ≤ (Real.exp (a+b)-1)*‖w‖ := by
  obtain ⟨z₁, hz₁, hn₁⟩ := hU hu
  obtain ⟨z₂, hz₂, hn₂⟩ := hV hz₁
  have hzNorm : ‖z₁‖ ≤ Real.exp a*‖w‖ := by
    have h := norm_le_insert' z₁ (U w)
    rw [U.norm_map] at h
    exact h.trans ((add_le_add (le_refl _) hn₁).trans_eq (by ring))
  refine ⟨z₂, hz₂, ?_⟩
  have he : z₂ - V (U w) = (z₂ - V z₁) + V (z₁-U w) := by rw [map_sub]; abel
  rw [he]
  have hvNorm : ‖V (z₁-U w)‖ ≤ (Real.exp a-1)*‖w‖ := by rw [V.norm_map]; exact hn₁
  have hb₀ : 0 ≤ Real.exp b-1 := sub_nonneg.mpr (Real.one_le_exp hb)
  exact (norm_add_le _ _).trans
    ((add_le_add (hn₂.trans (mul_le_mul_of_nonneg_left hzNorm hb₀)) hvNorm).trans_eq (by
      rw [Real.exp_add]
      ring))

/-- A unit of each colour, in either order and at either sign, has
arbitrarily small applied cost once their common rate is chosen late. -/
theorem wickVertexDyadic_orderedColour_unitRate {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {t s : ℝ}, |t| ≤ 1 → |s| ≤ 1 →
      Real.exp (η*|t|+η*|s|)-1 ≤ ε := by
  let η := Real.log (1+ε)/2
  have hη : 0 < η := div_pos (Real.log_pos (by linarith)) (by norm_num)
  refine ⟨η, hη, fun {t s} ht hs => ?_⟩
  have hm := add_le_add (mul_le_mul_of_nonneg_left ht hη.le) (mul_le_mul_of_nonneg_left hs hη.le)
  have hArgs : η*|t|+η*|s| ≤ Real.log (1+ε) := hm.trans_eq (by unfold η; ring)
  refine (sub_le_sub_right (Real.exp_le_exp.mpr hArgs) _).trans_eq ?_
  rw [Real.exp_log (by linarith : 0 < 1+ε)]
  ring

/-- Negative physical time is the unitary inverse on the same orbit. -/
theorem wickVertexDyadic_signedColour_inverse {H : Hilbert} (V : ℝ → Unitary H H)
    (hV : ∀ s t (u : H.E), V s (V t u) = V (s+t) u) (t : ℝ) (u : H.E) :
    (V t).symm u = V (-t) u := by
  have hZero (v : H.E) : V 0 v = v :=
    (V 0).injective (by simpa only [add_zero] using hV 0 0 v)
  apply (V t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hV, add_neg_cancel, hZero]

end QG.Scalar.Fields
