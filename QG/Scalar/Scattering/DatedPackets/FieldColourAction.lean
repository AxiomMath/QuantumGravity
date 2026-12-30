import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows
import QG.Scalar.Scattering.DatedPackets.FieldJoinDerivation
import QG.Scalar.Scattering.DatedPackets.FieldJoinProjection
import QG.Scalar.Scattering.DatedPackets.FieldWindowAction
import QG.Scalar.Scattering.DatedPackets.FieldWindowCount

/-! The literal physical colour acts on finite field groups when the
unprojected shell generators satisfy the clipped join rule. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields

variable {c : Constants} {x : Realized c}

local instance fieldColourActionRat : NormedAlgebra ℚ (Op x.H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

/-- The shell join rule yields the field-group action of the physical
colour at every time and in both scattering directions. -/
theorem fieldColourAction_of_shells (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} (C : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (hCoeff : ∀ n a, |F n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (i : Fin 2) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let avg (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∀ (U : ℕ → ℕ → Op x.H),
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, avg n (U j n + (U j n).adjoint)
      ∀ (W : ℕ → ℝ → Unitary x.H x.H) (V : ℝ → Unitary x.H x.H),
        (∀ M (t : ℝ) (u : x.H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
        (∀ M t (u : x.H.E), wickVertexDyadic_colourTailVacuum S d J i.val M u = u →
          V t u = W M (-t/c.hbar) u) →
        (∀ j n, FieldJoinRule x S (D j) (U j n + (U j n).adjoint)) →
        ∀ k out t, FieldGroupAction (x := x) S k out (V t) := by
  intro r ℓ D avg hI hCover U hU A W V hW hAgree hJoin
  obtain ⟨U₀, hU₀, _, hConv₀, hSelf, hBound, hOut₀, hExact₀, _, _⟩ :=
    wickVertexDyadic_projectedBlockWindows C c R hρ hρ₀ hρ₁ S hd J hJ I cap F
      hCoeff hCap hC₁ hC₂ i hI hCover
  have hSame : U₀ = U := by
    funext j n
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    exact (hU₀ j n u v).trans (hU j n u v).symm
  subst U₀
  have hConv (u : x.H.E) :
      Tendsto (fun j => x.F.energy.P (Iic (D j)) u) atTop (𝓝 u) := by
    simpa only [hF] using hConv₀ u
  have hOut (M j m : ℕ) (u : x.H.E) (hu : boundedEnergy x (D j) u) :
      boundedEnergy x (D (j+1)) (A M m u) := by
    simpa only [boundedEnergy, hF] using
      hOut₀ M j m u (by simpa only [boundedEnergy, hF] using hu)
  have hExact (M j m : ℕ) (hm : j+1 ≤ m) (u : x.H.E) (hu : boundedEnergy x (D j) u) :
      A M m u = A M (j+1) u :=
    hExact₀ M j m hm u (by simpa only [boundedEnergy, hF] using hu)
  have hb : 0 < 2*C₁+1 := by linarith [c.quantum]
  have hNonneg (j : ℕ) : 0 ≤ D j := mul_nonneg hb.le (by positivity)
  have hMon : Monotone D := fun _ _ hj =>
    mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hj) le_rfl) hb.le
  have hD : Tendsto D atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨hLow, hZero, hVac⟩ := fieldWindowCount_prefix C c R ρ S d J I cap F C₁ C₂ i U hU
  have hFlight := fieldWindowFlight_prefix S hF C R ρ d J I cap F C₁ C₂ i U hU
  have hPrefixJoin (M m : ℕ) : FieldJoinRule x S (D m) (A M m) :=
    FieldJoinRule.sum (wickVertexDyadic_colourBlockPrefix d i M)
      (fun n => avg n (U m n + (U m n).adjoint))
      (fun n _ => FieldJoinRule.projectedShell hF (hJoin m n) (C₁/r n) (C₂/(r n)^2))
  have hRule (M k j : ℕ) : ∀ᶠ m in atTop, FieldDerivation (x := x) S k (D j) (A M m) := by
    obtain ⟨l, hl⟩ := (hD.eventually (eventually_ge_atTop (max (D j) ((k : ℝ)*D j)))).exists
    filter_upwards [hD.eventually (eventually_ge_atTop (D l + D (l+1)))] with m hm
    exact (hPrefixJoin M m).derivation hF (hMon (Nat.le_succ l)) hm (hOut M l m)
      (hLow M m) (hVac M m) (hFlight M m) (hNonneg j)
      ((le_max_left _ _).trans hl) ((le_max_right _ _).trans hl)
  intro k out t
  refine fieldGroupAction_of_colourTailVacuum S hF k out d J i.val (V t)
    (fun M => W M (-t/c.hbar)) (fun M u hu => hAgree M t u hu) ?_
  intro M
  obtain ⟨K, hK, hKB⟩ := hBound M
  exact fieldGroupAction_of_windows S hF D (A M) (hSelf M) (W M) (hW M) k out
    hD hMon hConv (hOut M) (hExact M) hK hKB (hLow M) (hZero M) (hRule M k) (-t/c.hbar)

end QG.Scalar.Scattering
