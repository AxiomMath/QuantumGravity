import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourBandWindow
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActivePrefix

/-! The exponential upper tail on a union of whole colour blocks. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private impulseActiveWeight impulseActiveWeight_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

variable {H : Hilbert} {c : Constants}

local instance colourActiveTailRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- Given vacuum in the forbidden annuli, the literal colour group
has an exponential strict upper tail, uniformly in both strong-limit
indices. The times have their original normalization by `c.hbar`. -/
theorem colour_active_tail {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (S : Sectors H) (i : Fin 2) (K : ℕ)
      {B Bad : Set ℝ} (hB : MeasurableSet B) (hBad : MeasurableSet Bad)
      (removed : ℕ → Prop)
      (U : ℕ → ℕ → Op H) (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H),
    let E := impulseActiveEnergy S c.hbar (hB.preimage continuous_norm.measurable)
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ n := wickVertexDyadicStageLength (w.J n)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    let band := {k : Space3 | ‖k‖ ∈ B}
    let bad := {k : Space3 | ‖k‖ ∈ Bad}
    let P := ((relativeEntry_countBandNumber bad (hBad.preimage continuous_norm.measurable)).spectral S).P (Iio 1)
    let ann n := {k : Space3 | ‖k‖ ∈ Icc (1/(24*r n*ℓ n)) (6/r n)}
    let G (j n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
      (U j n + (U j n).adjoint)
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, G j n
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → ann n ⊆ band ∨ Disjoint (ann n) band) →
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → removed n → ann n ⊆ bad) →
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → ¬ removed n → Disjoint (ann n) bad) →
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → ¬ removed n → ann n ⊆ band → K ≤ Nat.sqrt (w.d+n)) →
    (∀ j n u v, ⟪u, U j n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ
      (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) u v) →
    (∀ M (t : ℝ) (u : H.E),
      Tendsto (fun j => exp (((t : ℂ)*Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
    (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
    ∀ {B₀ : ℝ}, 0 ≤ B₀ →
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → K ≤ Nat.sqrt (w.d+n) →
      ℓ n^122 * Real.sqrt ((w.cap n : ℝ)+1)/r n ≤ B₀) →
    ∀ {θ d b : ℝ}, 0 ≤ θ → 2*θ*(2*w.C₁/(2 : ℝ)^(K*K)) ≤ 1 →
    ∀ (t : ℝ) (u : H.E), P u = u → E.P (Iic d) u = u →
      ‖E.P (Ioi b) (V t u)‖ ≤
        Real.exp (θ*d - (θ * Real.exp (-(|t/c.hbar| * (Q*B₀))))*b) * ‖u‖ := by
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  obtain ⟨Q, hQ, hPref⟩ := colour_active_exp_prefix C c R hρ hρ₀ hρ₁ hC₁ hC₂
  refine ⟨Q, hQ, ?_⟩
  intro S i K B Bad hB hBad removed U W V E r ℓ D band bad P ann G A hSplit hHard hSoft hLate hU hW hV
    B₀ hB₀ hPrice θ d b hθ hStep t u hPu hu
  have hWindow := (colour_band_vacuum_window C R ρ w S i removed hBad U W V
    hHard hSoft hU hW hV).2
  let s (M : ℕ) := (wickVertexDyadic_colourBlockPrefix w.d i M).filter
    (fun n => ¬ removed n)
  let active (M : ℕ) := (s M).filter (fun n => ann n ⊆ band)
  let Aₛ (M j : ℕ) := ∑ n ∈ s M, G j n
  let τ := -t/c.hbar
  let eps := Real.exp (θ*d - (θ * Real.exp (-(|t/c.hbar| * (Q*B₀))))*b) * ‖u‖
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hD (j : ℕ) : 0 ≤ D j := by dsimp only [D]; positivity
  have hJ : ∀ᶠ j in atTop, b ≤ D j := by
    have hCoeff : 0 < 2*w.C₁+1 := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (b/(2*w.C₁+1))
    refine eventually_atTop.mpr ⟨n, fun j hj => ?_⟩
    have hh : b/(2*w.C₁+1) ≤ (j : ℝ)+1 := hn.le.trans
      ((Nat.cast_le.mpr hj).trans (by linarith))
    exact ((div_le_iff₀ hCoeff).mp hh).trans_eq (mul_comm _ _)
  have hSelf (M j : ℕ) : IsSelfAdjoint (Aₛ M j) := by
    change star (∑ n ∈ s M, G j n) = ∑ n ∈ s M, G j n
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (w.C₁/r n) (w.C₂/(r n)^2) _ ?_
    change star (U j n + star (U j n)) = U j n + star (U j n)
    rw [star_add, star_star, add_comm]
  have hFinite (M j : ℕ) (hj : b ≤ D j) :
      ‖E.P (Ioi b) (exp (((τ : ℂ)*Complex.I) • Aₛ M j) u)‖ ≤ eps := by
    have hPref' (a : ℝ) (ha : a ∈ Icc (0 : ℝ) θ) (x y : H.E) :
        let F := E.bounded (closingColourExpSymbol (D j) a)
        let J := E.bounded (closingColourHalfEnergySymbol (D j))
        ‖⟪x, F (Aₛ M j y) - Aₛ M j (F y)⟫_ℂ‖ ≤ Q*B₀*a * (‖J x‖ * ‖J (F y)‖) := by
      intro F J
      have hLate' (n : ℕ) (hn : n ∈ active M) : K ≤ Nat.sqrt (w.d+n) :=
        hLate n
          (wickVertexDyadic_mem_colourBlockPrefix.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
          (Finset.mem_filter.mp hn).2
      have hPrefActive := hPref S w.d ℓ (active M) w.I w.cap w.F hB
        (hD j) hB₀ ha.1 hℓ (fun n hn => (Finset.mem_filter.mp hn).2)
        (fun n _ => w.meets n) w.bounded
        (fun n hn => hPrice n
          (wickVertexDyadic_mem_colourBlockPrefix.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
          (hLate' n hn)) (by
          intro n hn
          have hK : K*K ≤ w.d+n := by
            simpa only [pow_two] using Nat.le_sqrt'.mp (hLate' n hn)
          have hScale : (2 : ℝ)^(K*K) ≤ r n := pow_le_pow_right₀ (by norm_num) hK
          have hWidth : 2*(w.C₁/r n) ≤ 2*w.C₁/(2 : ℝ)^(K*K) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hScale
          exact (mul_le_mul (mul_le_mul_of_nonneg_left ha.2 (by norm_num)) hWidth
            (by dsimp only [r]; positivity) (by positivity)).trans hStep)
          (U j) (hU j) x y
      have hInactive (n : ℕ) (hn : n ∈ s M) (hOff : n ∉ active M) :
          F (G j n y) - G j n (F y) = 0 := by
        have hDis : Disjoint (ann n) band :=
          (hSplit n (wickVertexDyadic_mem_colourBlockPrefix.mp (Finset.mem_filter.mp hn).1).2).resolve_left
            (fun hh => hOff (Finset.mem_filter.mpr ⟨hn, hh⟩))
        have hVband : MeasurableSet band := hB.preimage continuous_norm.measurable
        have hc : Commute (G j n) F :=
          bounded_commutes_of_events E (G j n) (fun B' hB' =>
            colour_projectedShell_additive_event C c R ρ (by positivity) (hℓ n)
              (w.I n) (w.meets n) S (w.cap n) (w.F n) (D j) (w.C₁/r n) (w.C₂/(r n)^2)
              (U j n) (hU j n) (impulseActiveWeight_measurable c.hbar hVband)
              (fun k hk => indicator_of_notMem (fun hb => disjoint_left.mp hDis hk hb) _)
              (fun k l hkl => by simp [impulseActiveWeight, band, hkl, indicator_apply]) hB')
            (closingColourExpSymbol_borel (D j) ha.1)
        exact sub_eq_zero.mpr (DFunLike.congr_fun hc.symm.eq y)
      have hSum : F (Aₛ M j y) - Aₛ M j (F y) =
          F ((∑ n ∈ active M, G j n) y) - (∑ n ∈ active M, G j n) (F y) := by
        simp only [Aₛ, sum_apply, map_sum, ← Finset.sum_sub_distrib]
        exact (Finset.sum_subset (Finset.filter_subset _ _) hInactive).symm
      rw [hSum]
      exact hPrefActive
    have hTail := rareReturn_closing_colour_exp_window_tail E
      (impulseActiveEnergy_nonnegative S c.quantum.le (hB.preimage continuous_norm.measurable))
      (Aₛ M j) (hSelf M j) (mul_nonneg hQ hB₀) hθ (hD j) hj hPref' τ u hu
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul] at hTail
    change ‖E.P (Ioi b) (exp (((τ : ℂ)*Complex.I) • Aₛ M j) u)‖ ≤
      Real.exp (θ*d - (θ * Real.exp (-(|τ| * (Q*B₀))))*b) * ‖u‖ at hTail
    rw [show |τ| = |t/c.hbar| by simp only [τ, neg_div, abs_neg]] at hTail
    exact hTail
  let Z := E.P (Ioi b)
  have hLimit (M : ℕ) : ‖Z (W M τ u)‖ ≤ eps :=
    le_of_tendsto (continuous_norm.tendsto _ |>.comp
      ((Z.continuous.tendsto _).comp (hWindow M τ u hPu))) (hJ.mono (hFinite M))
  exact le_of_tendsto' (continuous_norm.tendsto _ |>.comp
    ((Z.continuous.tendsto _).comp ((hV u).tendsto_at t))) hLimit

end QG.Scalar.Dynamics.Radiation
