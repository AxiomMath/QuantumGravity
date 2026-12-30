import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalTail
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePrefix
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPowerPropagation

/-! Exponential square-energy tails at late local-colour gaps. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (NewtonLocalGroup newtonLocalVacuum)
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A local colour starting in the gap vacuum and below half the square cap
has an exponential upper tail at every signed partial time. -/
theorem BroadLocalLimits.square {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}
    (lim : BroadLocalLimits Z F) (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ K : ℕ in atTop, ∀ (b : Bool), K % 2 = b.toNat →
      ∀ {θ R τ : ℝ}, 0 ≤ θ → θ ≤ (2 : ℝ)^(K*K) → ((2 : ℝ)^(K*K))⁻¹ ≤ R →
        |τ| ≤ c.hbar⁻¹ →
      let E := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      ∀ {v : completedHilbert.E}, newtonLocalVacuum K v = v → E.P (Iic (R/2)) v = v →
        ‖E.P (Ioi R) ((F b).flow τ v)‖ ≤ Real.exp (-(θ*R)/4)*‖v‖ := by
  obtain ⟨U, V, hU, hPrefix, hLimit⟩ := lim
  obtain ⟨k, hPrice⟩ := Einstein.opening_square_prefix Y
    (ε := c.hbar/4) (div_pos c.quantum (by norm_num))
  let w := Z.window
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  have hD (j : ℕ) : 0 ≤ D j := by
    have hC₁ : 0 ≤ w.C₁ := by linarith [w.energy, c.quantum]
    exact mul_nonneg (by linarith) (by positivity)
  filter_upwards [eventually_ge_atTop (w.d+k)] with K hK
  intro b hParity θ R τ hθ hθK hRK hτ E v hv hEnergy
  have hR : 0 ≤ R := (inv_nonneg.mpr (by positivity)).trans hRK
  let i : Fin 2 := if b then 1 else 0
  have hi : i.val = b.toNat := by cases b <;> rfl
  let Bad := Ioi (6/(2 : ℝ)^(K*K))
  let removed (n : ℕ) := Nat.sqrt (w.d+n) < K
  have hBad : MeasurableSet Bad := measurableSet_Ioi
  obtain ⟨hHard, hSoft⟩ := rareReturn_closing_colour_radial_gap w Z.start i K
    (hParity.trans hi.symm)
  have hWindow := (colour_band_vacuum_window C (ramp c) (profile c) w
    completedSectors i removed hBad (U i) (V i) (fun t => (F b).flow (-t/c.hbar))
    hHard (fun n hn h => hSoft n hn (le_of_not_gt h)) (hU i) (hPrefix i) (hLimit b)).2
  let keepDec : DecidablePred (fun n => ¬ removed n) := fun n =>
    @instDecidableNot (removed n) (Classical.propDecidable (removed n))
  let s (M : ℕ) := @Finset.filter ℕ (fun n => ¬ removed n) keepDec
    (wickVertexDyadic_colourBlockPrefix w.d i M)
  let A (M j : ℕ) := ∑ n ∈ s M, w.datedShell completedSectors (U i j) n
  have hLate (M n : ℕ) (hn : n ∈ s M) :
      k ≤ n ∧ θ ≤ r (Z.window.d+n) ∧ (r (Z.window.d+n))⁻¹ ≤ R := by
    have hKeep : K ≤ Nat.sqrt (w.d+n) :=
      le_of_not_gt ((@Finset.mem_filter ℕ _ keepDec _ n).mp hn).2
    have hIndex : K*K ≤ w.d+n := by
      simpa only [pow_two] using Nat.le_sqrt'.mp hKeep
    have hScale : (2 : ℝ)^(K*K) ≤ r (Z.window.d+n) :=
      pow_le_pow_right₀ (by norm_num) hIndex
    exact ⟨Nat.le_of_add_le_add_left (hK.trans ((Nat.le_mul_self K).trans hIndex)),
      hθK.trans hScale, (inv_anti₀ (by positivity) hScale).trans hRK⟩
  have hMatch (j n : ℕ) : U i j n = Y.U (D j) n := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact (hU i j n x y).trans (Y.windows (D j) (hD j) n x y).symm
  have hSelf (M j : ℕ) : IsSelfAdjoint (A M j) := by
    change star (∑ n ∈ s M, w.datedShell completedSectors (U i j) n) = _
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint
      completedSectors c.hbar (w.C₁/r (w.d+n)) (w.C₂/(r (w.d+n))^2) _ ?_
    change star (U i j n + star (U i j n)) = U i j n + star (U i j n)
    rw [star_add, star_star, add_comm]
  let f := closingColourExpSymbol R θ
  let G := E.bounded f
  let κ := c.hbar/4 * (θ*R)
  have hComm (M j : ℕ) (y : completedHilbert.E) :
      ‖G (A M j y) - A M j (G y)‖ ≤ κ * ‖G y‖ := by
    let z := G (A M j y) - A M j (G y)
    have hA : A M j = ∑ n ∈ s M, w.datedShell completedSectors (Y.U (D j)) n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [SplittingWindows.datedShell, hMatch]
    have hPair : ‖⟪z,z⟫_ℂ‖ ≤ κ * ‖z‖ * ‖G y‖ := by
      change ‖⟪z, G (A M j y) - A M j (G y)⟫_ℂ‖ ≤ _
      rw [hA]
      exact hPrice hθ hR (s M) (hLate M) (D j) (hD j) z y
    change ‖z‖ ≤ _
    by_cases hz : z = 0
    · rw [hz, norm_zero]
      exact mul_nonneg (by dsimp only [κ]; positivity [c.quantum]) (norm_nonneg _)
    · rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        pow_two, mul_right_comm κ] at hPair
      exact le_of_mul_le_mul_right hPair (norm_pos_iff.mpr hz)
  have hRate : κ * |τ| ≤ θ*R/4 := by
    calc
      _ ≤ κ * c.hbar⁻¹ :=
        mul_le_mul_of_nonneg_left hτ (by dsimp only [κ]; positivity [c.quantum])
      _ = _ := by
        dsimp only [κ]
        rw [show c.hbar/4 * (θ*R) * c.hbar⁻¹ =
          (θ*R/4) * (c.hbar * c.hbar⁻¹) by ring, mul_inv_cancel₀ c.quantum.ne', mul_one]
  have hFinite (M j : ℕ) :
      ‖G (exp (((τ : ℂ)*Complex.I) • A M j) v)‖ ≤ Real.exp (θ*R/4) * ‖G v‖ :=
    (wickVertexDyadic_boundedFlow_cutoffBound (A M j) (hSelf M j) G (hComm M j) τ v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hRate) (norm_nonneg _))
  have hBound (M : ℕ) : ‖G (V i M τ v)‖ ≤ Real.exp (θ*R/4) * ‖G v‖ := by
    have hPrefixLimit : Tendsto (fun j => exp (((τ : ℂ)*Complex.I) • A M j) v)
        atTop (𝓝 (V i M τ v)) := hWindow M τ v hv
    exact le_of_tendsto' (((G.continuous.tendsto _).comp hPrefixLimit).norm) (hFinite M)
  have hTime : -(-τ*c.hbar)/c.hbar = τ := by
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ c.quantum.ne']
  have hStrong := (hLimit b v).tendsto_at (-τ*c.hbar)
  rw [hTime] at hStrong
  have hGrowth : ‖G ((F b).flow τ v)‖ ≤ Real.exp (θ*R/4) * ‖G v‖ :=
    le_of_tendsto' (((G.continuous.tendsto _).comp hStrong).norm) hBound
  have hf : IsBoundedBorel f := closingColourExpSymbol_borel R hθ
  have hInput : ‖G v‖ ≤ Real.exp (θ*(R/2)) * ‖v‖ := by
    have hEq : G v = E.bounded (f * ind (Iic (R/2))) v := by
      change E.bounded f v = _
      rw [← boundedMul E hf (indBB measurableSet_Iic), boundedInd E measurableSet_Iic, hEnergy]
    rw [hEq]
    apply (E.bounded _).le_of_opNorm_le
    apply boundedNorm E (bbMul hf (indBB measurableSet_Iic)) (Real.exp_nonneg _)
    intro e
    by_cases he : e ∈ Iic (R/2)
    · rw [Pi.mul_apply, show ind (Iic (R/2)) e = 1 by simp [ind, he], mul_one]
      change ‖(Real.exp (θ * min e R) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans he) hθ)
    · simpa only [Pi.mul_apply, show ind (Iic (R/2)) e = 0 by simp [ind, he],
        mul_zero, norm_zero] using Real.exp_nonneg (θ*(R/2))
  have hDom (e : ℝ) : ‖ind (Ioi R) e‖ ≤ Real.exp (-(θ*R)) * ‖f e‖ := by
    by_cases he : e ∈ Ioi R
    · rw [show ind (Ioi R) e = 1 by simp [ind, he], norm_one]
      change 1 ≤ Real.exp (-(θ*R)) * ‖(Real.exp (θ * min e R) : ℂ)‖
      rw [min_eq_right he.le, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · rw [show ind (Ioi R) e = 0 by simp [ind, he], norm_zero]
      positivity
  let u := (F b).flow τ v
  obtain ⟨z, hz, hTail⟩ := graphOfDomination (indBB (measurableSet_Ioi (a := R))).1 hf.1
    (graphBounded E hf u) (Real.exp_nonneg _) (ae_of_all _ hDom)
  rw [graphUnique hz (graphBounded E (indBB measurableSet_Ioi) _), boundedInd E measurableSet_Ioi]
    at hTail
  calc
    _ ≤ Real.exp (-(θ*R)) * (Real.exp (θ*R/4) * (Real.exp (θ*(R/2)) * ‖v‖)) :=
      hTail.trans (mul_le_mul_of_nonneg_left (hGrowth.trans
        (mul_le_mul_of_nonneg_left hInput (Real.exp_nonneg _))) (Real.exp_nonneg _))
    _ = Real.exp (-(θ*R)/4) * ‖v‖ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

end QG.Scalar.Dynamics.Radiation
