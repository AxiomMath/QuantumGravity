import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicGraphStage
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows

/-! Clipped exponential commutators on the late scheduled annular rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private closingColour_halfCount_factor from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpPrefix

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- On one annulus the exponential commutator retains the two localized
half-energy norms, with the coefficient linear in the transfer width. -/
private theorem newton_colour_annular_exp {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D w δ : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D)
    (hw : 0 < w) (hShort : 2 * w ≤ 1) (hδ : 0 ≤ δ) (T : Op H)
    (hForm : ∀ u v : H.E, ‖⟪u, T v⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D u‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D v‖))
    (hTransfer : ∀ {V W : Set ℝ}, MeasurableSet V → MeasurableSet W →
      (∀ u ∈ V, ∀ v ∈ W, w ≤ |u - v|) →
      ((S.fock ħ).energy.P V).comp (T.comp ((S.fock ħ).energy.P W)) = 0)
    (x y : H.E) :
    let E := (S.fock ħ).energy
    let e := ħ / (24 * r * ℓ)
    let P := E.P (Iic D)
    let G := E.bounded (closingColourExpSymbol D 1)
    let J := E.bounded (closingColourHalfEnergySymbol D)
    let X := wickVertexDyadic_energyWeight S ħ r ℓ
    ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤
      24 * δ * w * (ℓ / e) * (‖X (P (J x))‖ * ‖X (P (J (G y)))‖) := by
  intro E e P G J X
  have hl : 0 < ℓ := zero_lt_one.trans_le hℓ
  have he : 0 < e := by dsimp only [e]; positivity
  have hRatio : 0 ≤ ℓ / e := div_nonneg hl.le he.le
  have hc := rareReturn_closing_colour_exp_shell S hħ hr hℓ hD hw T hδ hForm hTransfer
    (θ := 1) (U := D) zero_le_one x y
  change ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤ 6 * δ * (Real.exp (2 * 1 * w) - 1) *
    (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
      ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D (G y)‖) at hc
  rw [closingColour_halfCount_factor S hħ hr hℓ x,
    closingColour_halfCount_factor S hħ hr hℓ (G y),
    norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hc
  have hExp : Real.exp (2 * 1 * w) - 1 ≤ 4 * w := by
    have hp : 0 ≤ 2 * 1 * w := by positivity
    have h := Real.abs_exp_sub_one_le (show |2 * 1 * w| ≤ 1 by rwa [abs_of_nonneg hp, mul_one])
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hp)), abs_of_nonneg hp] at h
    linarith
  have hCoeff : 6 * δ * (Real.exp (2 * 1 * w) - 1) * (ℓ / e) ≤ 24 * δ * w * (ℓ / e) := by
    calc
      _ ≤ 6 * δ * (4 * w) * (ℓ / e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hRatio
      _ = _ := by ring
  refine (hc.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))
  change 6 * δ * (Real.exp (2 * 1 * w) - 1) *
    ((Real.sqrt (ℓ / e) * ‖X (P (J x))‖) *
      (Real.sqrt (ℓ / e) * ‖X (P (J (G y)))‖)) = _
  rw [show (Real.sqrt (ℓ / e) * ‖X (P (J x))‖) * (Real.sqrt (ℓ / e) * ‖X (P (J (G y)))‖) =
    (Real.sqrt (ℓ / e)) ^ 2 * (‖X (P (J x))‖ * ‖X (P (J (G y)))‖) by ring, Real.sq_sqrt hRatio]
  ring

/-- The scheduled rows have a uniformly small exponential commutator on
every finite set beyond a common index, at every nonnegative energy clip. -/
theorem newton_colour_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1 / 4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Windows} {j₀ : ℕ}
    (hW : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, k ≤ n) → ∀ D ≥ (0 : ℝ),
    let r (n : ℕ) := (2 : ℝ) ^ (w.d + n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    ∀ U : ℕ → Op completedHilbert,
      (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n)
        (w.I n) completedSectors (w.cap n) (w.F n) D u v) →
      ∀ B : ℕ → Op completedHilbert, (∀ n, NewtonColourMask c (B n)) →
      ∀ x y : completedHilbert.E,
        let E : Spectrum completedHilbert := (base c).F.energy
        let G := E.bounded (closingColourExpSymbol D 1)
        let A := ∑ n ∈ s, B n * wickVertexDyadic_projectedShell completedSectors c.hbar
          (w.C₁ / r n) (w.C₂ / (r n) ^ 2) (U n + (U n).adjoint) * B n
        ‖⟪x, G (A y) - A (G y)⟫_ℂ‖ ≤ ε * D * (‖x‖ * ‖G y‖) := by
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let C₀ := 24 * K * (48 * w.C₁ / c.hbar)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity [c.quantum]
  let Q := C₀ * 288
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let price := ε / (Q + 1)
  have hQ₁ : 0 < Q + 1 := by positivity
  have hPrice₀ : 0 ≤ price := div_nonneg hε.le hQ₁.le
  have hQB : Q * price ≤ ε := by
    calc
      _ ≤ (Q + 1) * price := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hPrice₀
      _ = ε := mul_div_cancel₀ _ hQ₁.ne'
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 122 (div_pos hε hQ₁)
  have hr : Tendsto (fun n : ℕ => (2 : ℝ) ^ (w.d + n)) atTop atTop := by
    refine ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat w.d)).congr fun n => ?_
    exact congrArg (fun m : ℕ => (2 : ℝ) ^ m) (Nat.add_comm n w.d)
  have hJt : Tendsto w.J atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (W.unbounded.comp hr)).congr fun n => (hW.index n).symm
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((hJt.eventually_ge_atTop jmin).and (hr.eventually_ge_atTop (max 2 (4 * w.C₁))))
  refine ⟨k, ?_⟩
  intro s hs D hD r ℓ U hU B hB x y E G A
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hcap (n : ℕ) : (w.cap n : ℝ) ≤ 2 * (r n) ^ 2 * (w.J n) ^ (-1 / 8 : ℝ) := by
    rw [hW.cap n, QG.Scalar.Integration.RegisteredSplitting.occupation, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hJ₀ : 0 ≤ w.J n := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage n).1
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ₀ _))) (by norm_num)
  have hPrice (n : ℕ) (hn : n ∈ s) : ℓ n ^ 122 * Real.sqrt ((w.cap n : ℝ) + 1) / r n ≤ price := by
    obtain ⟨hj, hrad⟩ := hk n (hs n hn)
    exact hStage ((le_max_left _ _).trans hrad) hj (w.stage n).2 (hcap n)
  have hShort (n : ℕ) (hn : n ∈ s) : 2 * (1 : ℝ) * (2 * (w.C₁ / r n)) ≤ 1 := by
    have hrad := (hk n (hs n hn)).2
    have hWidth : w.C₁ / r n ≤ 1 / 4 := by
      apply (div_le_iff₀ (show 0 < r n by dsimp only [r]; positivity)).mpr
      linarith only [(le_max_right 2 (4 * w.C₁)).trans hrad]
    linarith only [hWidth]
  let J := E.bounded (closingColourHalfEnergySymbol D)
  have hJ : ‖J‖ ≤ Real.sqrt D := by
    refine Recognition.boundedNorm E (closingColourHalfEnergySymbol_borel D)
      (Real.sqrt_nonneg _) fun z => ?_
    rw [closingColourHalfEnergySymbol, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le hD (min_le_right z D))
  have hJv (v : completedHilbert.E) : ‖J v‖ ≤ Real.sqrt D * ‖v‖ :=
    (J.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  let T₀ (n : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁ / r n) (w.C₂ / (r n) ^ 2) (U n + (U n).adjoint)
  let T (n : ℕ) := B n * T₀ n * B n
  let X (n : ℕ) := wickVertexDyadic_energyWeight completedSectors c.hbar (r n) (ℓ n)
  let P := E.P (Iic D)
  have hr₀ (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hℓ₀ (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  have hBessel (v : completedHilbert.E) : ∑ n ∈ s, ‖X n (P v)‖ ^ 2 ≤ 288 * ‖v‖ ^ 2 :=
    (wickVertexDyadic_energyWeight_bessel completedSectors w.d ℓ hℓ₀ c.hbar c.quantum.le s
      (P v)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((fromSpectral E).toEvents.contract measurableSet_Iic v) 2) (by norm_num))
  have hShell (n : ℕ) (hn : n ∈ s) :
      ‖⟪x, G (T n y) - T n (G y)⟫_ℂ‖ ≤
        C₀ * price * (‖X n (P (J x))‖ * ‖X n (P (J (G y)))‖) := by
    let e := c.hbar / (24 * r n * ℓ n)
    let width := 2 * (w.C₁ / r n)
    let δ := K * ℓ n ^ 120 * (r n)⁻¹ * Real.sqrt ((w.cap n : ℝ) + 1)
    let H := wickVertexDyadic_clippedCountWeight completedSectors c.hbar (r n) (ℓ n) D
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    have hw : 0 < width := mul_pos (by norm_num) (div_pos hC₁ (hr₀ n))
    have hRaw (u v : completedHilbert.E) : ‖⟪u, T₀ n v⟫_ℂ‖ ≤ δ * (‖H u‖ * ‖H v‖) := by
      dsimp only [H]
      rw [wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum (hr₀ n) (hℓ₀ n),
        wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum (hr₀ n) (hℓ₀ n)]
      exact hBound (hr₀ n) (hℓ n) (w.I n) (w.meets n) completedSectors hD (w.cap n) (w.F n)
        (w.bounded n) (U n) (hU n) _ _ u v
    have hHalf (v : completedHilbert.E) : ‖H (B n v)‖ ≤ ‖H v‖ := by
      have hc : Commute (B n) H := (hB n).halfCount (hr₀ n) (hℓ₀ n) D
      have hv : H (B n v) = B n (H v) := congrArg (fun L : Op completedHilbert => L v) hc.eq.symm
      rw [hv]
      exact (hB n).contract _
    have hForm (u v : completedHilbert.E) : ‖⟪u, T n v⟫_ℂ‖ ≤ δ * (‖H u‖ * ‖H v‖) := by
      change ‖⟪u, B n (T₀ n (B n v))⟫_ℂ‖ ≤ _
      rw [← ContinuousLinearMap.adjoint_inner_left, (hB n).self.adjoint_eq]
      exact (hRaw (B n u) (B n v)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (hHalf u) (hHalf v) (norm_nonneg _) (norm_nonneg _)) hδ)
    have hTransfer {V W : Set ℝ} (hV : MeasurableSet V) (hW' : MeasurableSet W)
        (hSep : ∀ u ∈ V, ∀ v ∈ W, width ≤ |u - v|) :
        (E.P V).comp ((T n).comp (E.P W)) = 0 := by
      have hRawTransfer : E.P V * T₀ n * E.P W = 0 := by
        rw [mul_assoc]
        exact (wickVertexShellOrdered_transfer completedSectors c.hbar (div_pos hC₁ (hr₀ n))
          (div_pos hC₂ (sq_pos_of_pos (hr₀ n)))
          (wickVertexDyadic_physicalSymmetry completedSectors (U n + (U n).adjoint))).1 hV hW' hSep
      have hLeft : Commute (B n) (E.P V) := (hB n).energy hV
      have hRight : Commute (B n) (E.P W) := (hB n).energy hW'
      change E.P V * (B n * T₀ n * B n) * E.P W = 0
      calc
        _ = (E.P V * B n) * T₀ n * (B n * E.P W) := by simp only [mul_assoc]
        _ = (B n * E.P V) * T₀ n * (E.P W * B n) := by rw [hLeft.eq.symm, hRight.eq]
        _ = B n * (E.P V * T₀ n * E.P W) * B n := by simp only [mul_assoc]
        _ = 0 := by rw [hRawTransfer, mul_zero, zero_mul]
    have hc := newton_colour_annular_exp completedSectors c.quantum (hr₀ n) (hℓ n) hD hw
      (by simpa only [mul_one, width] using hShort n hn) hδ (T n) hForm hTransfer x y
    change ‖⟪x, G (T n y) - T n (G y)⟫_ℂ‖ ≤
      24 * δ * width * (ℓ n / e) * (‖X n (P (J x))‖ * ‖X n (P (J (G y)))‖) at hc
    have hRatio : width * (ℓ n / e) = (48 * w.C₁ / c.hbar) * ℓ n ^ 2 := by
      dsimp only [width, e]
      field_simp [ne_of_gt c.quantum, ne_of_gt (hr₀ n), ne_of_gt (hℓ₀ n)]
      ring
    have hCoeff : 24 * δ * width * (ℓ n / e) ≤ C₀ * price := by
      calc
        _ = C₀ * (ℓ n ^ 122 * Real.sqrt ((w.cap n : ℝ) + 1) / r n) := by
          rw [show 24 * δ * width * (ℓ n / e) = 24 * δ * (width * (ℓ n / e)) by ring, hRatio]
          dsimp only [C₀, δ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPrice n hn) hC₀
    exact hc.trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))
  have hSum : ‖⟪x, G (A y) - A (G y)⟫_ℂ‖ ≤ Q * price * (‖J x‖ * ‖J (G y)‖) := by
    change ‖⟪x, G ((∑ n ∈ s, T n) y) - (∑ n ∈ s, T n) (G y)⟫_ℂ‖ ≤ _
    simp only [sum_apply, map_sum, ← Finset.sum_sub_distrib, inner_sum]
    calc
      _ ≤ ∑ n ∈ s, ‖⟪x, G (T n y) - T n (G y)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ s, C₀ * price * (‖X n (P (J x))‖ * ‖X n (P (J (G y)))‖) :=
        Finset.sum_le_sum fun n hn => hShell n hn
      _ ≤ C₀ * price * (Real.sqrt (∑ n ∈ s, ‖X n (P (J x))‖ ^ 2) *
          Real.sqrt (∑ n ∈ s, ‖X n (P (J (G y)))‖ ^ 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s _ _) (by positivity)
      _ ≤ _ := by
        have hx := Real.sqrt_le_sqrt (hBessel (J x))
        have hy := Real.sqrt_le_sqrt (hBessel (J (G y)))
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (288 : ℝ)), Real.sqrt_sq (norm_nonneg _)] at hx hy
        refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (Real.sqrt_nonneg _) (by positivity))
          (by positivity)).trans_eq ?_
        rw [show (Real.sqrt 288 * ‖J x‖) * (Real.sqrt 288 * ‖J (G y)‖) =
          (Real.sqrt 288) ^ 2 * (‖J x‖ * ‖J (G y)‖) by ring, Real.sq_sqrt (by norm_num)]
        dsimp only [Q]
        ring
  calc
    _ ≤ Q * price * (‖J x‖ * ‖J (G y)‖) := hSum
    _ ≤ ε * (‖J x‖ * ‖J (G y)‖) := mul_le_mul_of_nonneg_right hQB (by positivity)
    _ ≤ ε * ((Real.sqrt D * ‖x‖) * (Real.sqrt D * ‖G y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hJv x) (hJv (G y)) (norm_nonneg _) (by positivity)) hε.le
    _ = ε * (Real.sqrt D) ^ 2 * (‖x‖ * ‖G y‖) := by ring
    _ = _ := by rw [Real.sq_sqrt hD]

end QG.Scalar.Fields
