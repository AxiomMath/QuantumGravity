import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyGroup
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourGroupLimit

/-! The Stone spectrum of the full literal physical square-block colour. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private exponentialGroup from QG.Scalar.Fields.Operators.PlateauFit

local instance physicalColourNormedAlgebraRat {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem wickVertexDyadic_exponentialGroup_intertwine {H : Hilbert}
    (P B B' : Op H) (hB : IsSelfAdjoint B) (hB' : IsSelfAdjoint B')
    (h : SemiconjBy P B B') (t : ℝ) (u : H.E) :
    P (exponentialGroup B hB t u) = exponentialGroup B' hB' t (P u) := by
  have he := (((h.smul_right Complex.I).smul_right t).exp_right).eq
  exact DFunLike.congr_fun he u

set_option maxHeartbeats 900000 in
/-- The actual full-colour group on the original Fock space. Each finite
prefix is the strong limit of the bounded literal energy-window groups.
On the annular vacuum range the limiting spectrum has the exact
finite-prefix Stone graph, and on a fixed free-energy clip that graph
has the stabilized bounded shell action. The physical time uses
`exp(-it G/ħ)`. -/
theorem wickVertexDyadic_physicalColourGroup {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {H : Hilbert} (S : Sectors H) {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1) (hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (i : Fin 2) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let P (j : ℕ) := (S.fock c.hbar).energy.P (Iic (D j))
    let Q := wickVertexDyadic_colourTailVacuum S d J i.val
    let avg (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) ∧
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, avg n (U j n + (U j n).adjoint)
      ∃ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (G : Spectrum H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) ∧
        (∀ s t (u : H.E), V s (V t u) = V (s+t) u) ∧
        (∀ u : H.E, Continuous fun t => V t u) ∧
        (∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) ∧
        (∀ M t (u : H.E), Q M u = u → V t u = W M (-t/c.hbar) u) ∧
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) ∧
        (∀ M (u w : H.E), Q M u = u →
          (Graph G.operator u w ↔ HasDerivAt (fun t => W M t u) (Complex.I • w) 0)) ∧
        ∀ M j (u : H.E), Q M u = u → P j u = u → Graph G.operator u (A M (j+1) u) := by
  intro r ℓ D P Q avg hI hCover
  obtain ⟨U, hU, hP, hPLim, hSelf, hBound, hOut, hExact, hComm, hAgree⟩ :=
    wickVertexDyadic_projectedBlockWindows C c R hρ hρ₀ hρ₁ S hd J hJ I cap F hF hCap hC₁ hC₂ i
      hI hCover
  refine ⟨U, hU, ?_⟩
  intro A
  have hFinite (M : ℕ) : ∃ W : ℝ → Unitary H H,
      (∀ t (u : H.E), Tendsto (fun j => exponentialGroup (A M j) (hSelf M j) t u)
        atTop (𝓝 (W t u))) ∧
      (∀ s t (u : H.E), W s (W t u) = W (s+t) u) ∧
      (∀ u : H.E, Continuous fun t => W t u) ∧
      ∀ j (u : H.E), P j u = u → HasDerivAt (fun t => W t u) (Complex.I • A M (j+1) u) 0 := by
    obtain ⟨K, hK, hKBound⟩ := hBound M
    exact wickVertexDyadic_energyGroup P (A M) hP hPLim (hSelf M) (hOut M) (hExact M) hK hKBound
  choose W hW hGroup hCont hDer using hFinite
  have hQ (M : ℕ) : (Q M).comp (Q M) = Q M :=
    (wickVertexDyadic_colourTailVacuum_absorb S d J i.val (le_refl M)).1
  have hIntertwine (M M' : ℕ) (h : M ≤ M') (t : ℝ) (u : H.E) :
      Q M (W M t u) = W M' t (Q M u) := by
    apply tendsto_nhds_unique (((Q M).continuous.tendsto _).comp (hW M t u))
    refine (hW M' t (Q M u)).congr fun j => ?_
    have he : SemiconjBy (Q M) (A M j) (A M' j) :=
      (hComm M j).eq.trans (hAgree M M' j h).symm
    exact (wickVertexDyadic_exponentialGroup_intertwine (Q M) (A M j) (A M' j)
      (hSelf M j) (hSelf M' j) he t u).symm
  obtain ⟨V₀, G, hLaw, hC, hPhase, hOn, hStone⟩ :=
    wickVertexDyadic_colourGroupLimit Q W hQ (wickVertexDyadic_colourTailVacuum_tendsto S d J i.val)
      hGroup hCont (fun M => hIntertwine M M le_rfl)
      (fun M M' h t u => (hIntertwine M M' h t u).symm.trans (hIntertwine M M le_rfl t u))
  let V (t : ℝ) := V₀ (-t/c.hbar)
  refine ⟨W, V, G, ?_, ?_, ?_, fun t u => hPhase _ u, fun M t u hu => hOn M _ u hu, ?_, hStone, ?_⟩
  · intro M t u
    refine (hW M t u).congr fun j => ?_
    change exp (t • (Complex.I • A M j)) u = exp ((((t : ℂ) * Complex.I) • A M j)) u
    rw [← Complex.real_smul, smul_assoc]
  · intro s t u
    dsimp only [V]
    rw [hLaw, neg_add, add_div]
  · intro u
    exact (hC u).comp (by fun_prop)
  · intro u
    have hTail : Tendsto (fun M => 2 * ‖u - Q M u‖) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := u)).sub
        (wickVertexDyadic_colourTailVacuum_tendsto S d J i.val u)).norm.const_mul (2 : ℝ))
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hTail.eventually_lt_const hε] with M hM t
    let τ := -t/c.hbar
    have hId : Q M (Q M u) = Q M u := DFunLike.congr_fun (hQ M) u
    have hFix : V t (Q M u) = W M τ (Q M u) := hOn M τ (Q M u) hId
    have hMid : dist (W M τ (Q M u)) (V t (Q M u)) = 0 := by
      rw [← hFix, dist_self]
    calc
      dist (V t u) (W M τ u) = dist (W M τ u) (V t u) := dist_comm ..
      _ ≤ dist (W M τ u) (W M τ (Q M u)) +
          (dist (W M τ (Q M u)) (V t (Q M u)) + dist (V t (Q M u)) (V t u)) :=
        (dist_triangle4 ..).trans_eq (add_assoc ..)
      _ = 2 * ‖u - Q M u‖ := by
        rw [hMid, zero_add, (W M τ).isometry.dist_eq, (V t).isometry.dist_eq,
          dist_comm (Q M u) u, dist_eq_norm, two_mul]
      _ < ε := hM
  · intro M j u hAnn hEnergy
    exact (hStone M u _ hAnn).mpr (hDer M j u hEnergy)

end QG.Scalar.Fields
