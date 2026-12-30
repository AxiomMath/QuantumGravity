import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePrefix

/-! Pass the capped square commutator first through the prescribed
count sum and then through the strong energy limit. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

/-- Count-local row estimate, uniform in the energy truncation. -/
def OpeningSquareClip (c : Constants) (A : ℕ → Op completedHilbert) (θ R κ : ℝ) : Prop :=
  let G := ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).bounded
    (closingColourExpSymbol R θ)
  ∀ n (x y : completedHilbert.E), finiteCount (base c) n y →
    ‖⟪x, G (A n y) - A n (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖

theorem opening_square_count {θ R : ℝ} (hθ : 0 ≤ θ) {n : ℕ} {y : completedHilbert.E}
    (hy : finiteCount (base c) n y) :
    finiteCount (base c) n ((Sq).bounded (closingColourExpSymbol R θ) y) := by
  refine (finiteCount_iff (x := base c) n _).mpr fun m hm => ?_
  filter_upwards [(relativeEntry_countSquareEnergy c.hbar).spectral_bounded completedSectors
    (closingColourExpSymbol_borel R hθ) m y, (finiteCount_iff (x := base c) n y).mp hy m hm]
    with k hG hz
  change completedSectors.wave m y k = (0 : Spins m → ℂ) at hz
  change completedSectors.wave m _ k = (0 : Spins m → ℂ)
  rw [hG,hz,smul_zero]

private theorem opening_square_limit {keep : ℕ → Prop} [DecidablePred keep]
    {A : ℕ → Op completedHilbert} (row : NewtonColourAt Z.window Y.U (fun _ => 1) keep A)
    {θ R κ : ℝ} (hθ : 0 ≤ θ)
    (price : ∀ s : Finset ℕ, (∀ i ∈ s, keep i) → ∀ D ≥ (0:ℝ), ∀ x y : completedHilbert.E,
      let G := (Sq).bounded (closingColourExpSymbol R θ)
      let T := ∑ i ∈ s, Z.window.datedShell completedSectors (Y.U D) i
      ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) :
    OpeningSquareClip c A θ R κ := by
  unfold OpeningSquareClip
  intro G n x y hy
  let P (D : ℕ) : Op completedHilbert := (base c).F.energy.P (Iic (D:ℝ))
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
  let T D := P D * A n * P D
  have hGy : Q (G y) = G y := opening_square_count hθ hy
  have hLimit := ((G.continuous.tendsto _).comp (row.strong n y)).sub (row.strong n (G y))
  refine le_of_tendsto' ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hLimit).norm fun D => ?_
  let S := Z.window.datedShell completedSectors (Y.U D)
  let V i := if keep i then S i * Q else 0
  have sum : HasSum V (T D) := row.identity_sum (Nat.cast_nonneg D) n
  have ht (v : completedHilbert.E) :
      Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, V i) v) atTop (𝓝 (T D v)) :=
    ((ContinuousLinearMap.apply ℂ completedHilbert.E v).continuous.tendsto _).comp sum.tendsto_sum_nat
  have hFin := ((G.continuous.tendsto _).comp (ht y)).sub (ht (G y))
  refine le_of_tendsto' ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hFin).norm fun m => ?_
  let s := (Finset.range m).filter keep
  have hSum : (∑ i ∈ Finset.range m, V i) = (∑ i ∈ s, S i) * Q := by
    change (∑ i ∈ Finset.range m, if keep i then S i * Q else 0) = _
    rw [← Finset.sum_filter,← Finset.sum_mul]
  change ‖⟪x, G ((∑ i ∈ Finset.range m, V i) y) -
    (∑ i ∈ Finset.range m, V i) (G y)⟫_ℂ‖ ≤ _
  rw [hSum,mul_apply_eq_comp,mul_apply_eq_comp,show Q y = y from hy,hGy]
  exact price s (fun i hi => (Finset.mem_filter.mp hi).2) D (Nat.cast_nonneg D) x y

/-- The incident band forces both kinds of shells far enough out to
use the very same exponential and square cap. -/
theorem opening_square_clips {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8:ℝ), ∀ j, d/256 ≤ c.mass * (10^5 * r j) →
    ∀ i, let θ := d^(1/4:ℝ)
      OpeningSquareClip c (fun n => Y.K i n j) θ R (ε * (θ*R)) ∧
      OpeningSquareClip c (fun n => Y.A false i n j) θ R (ε * (θ*R)) := by
  obtain ⟨k,hk⟩ := opening_square_prefix Y hε
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have high := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),high.eventually_gt_atTop (r (Z.window.d+k)),
    high.eventually_ge_atTop (256*c.mass*10^5)] with d hd hk' hMass
  intro R hR j hj i θ
  have hd₀ := zero_lt_one.trans_le hd
  have hθ : 0 < θ := Real.rpow_pos_of_pos hd₀ _
  have hTime : θ ≤ r j ^ (2/3:ℝ) := by
    have hBase : d ^ (1/2:ℝ) ≤ r j := by
      apply (mul_le_mul_iff_right₀ (show 0 < 256*c.mass*10^5 by positivity)).mp
      calc
        _ ≤ θ * d^(1/2:ℝ) := mul_le_mul_of_nonneg_right hMass (Real.rpow_nonneg hd₀.le _)
        _ ≤ d := by
          dsimp only [θ]
          rw [← Real.rpow_add hd₀]
          exact Real.rpow_le_self_of_one_le hd (by norm_num)
        _ ≤ _ := by linarith only [hj]
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hd₀.le _) hBase (by norm_num : (0:ℝ) ≤ 2/3))
    rw [← Real.rpow_mul hd₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hCap : θ⁻¹ ≤ R := by
    dsimp only [θ]
    rw [← Real.rpow_neg hd₀.le]
    exact (Real.rpow_le_rpow_of_exponent_le hd (by norm_num : -(1/4:ℝ) ≤ -1/8)).trans hR
  have row {keep : ℕ → Prop} [DecidablePred keep] {A : ℕ → Op completedHilbert}
      (h : NewtonColourAt Z.window Y.U (fun _ => 1) keep A)
      (late : ∀ n, keep n → θ ≤ r (Z.window.d+n)) :
      OpeningSquareClip c A θ R (ε * (θ*R)) := by
    apply opening_square_limit Y h hθ.le
    intro s hs
    refine hk hθ.le ((inv_pos.mpr hθ).le.trans hCap) s fun n hn => ?_
    have ht := late n (hs n hn)
    refine ⟨?_,ht,(inv_anti₀ hθ ht).trans hCap⟩
    by_contra! hnk
    exact hk'.not_ge (ht.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.add_le_add_left hnk.le Z.window.d)))
  have hOne : 1 ≤ r j := one_le_pow₀ (by norm_num)
  exact ⟨row (Y.common i j) (fun n hn =>
    hTime.trans ((Real.rpow_le_self_of_one_le hOne (by norm_num)).trans
      ((le_self_pow₀ hOne (by decide : (16:ℕ) ≠ 0)).trans hn.2.le))),
    row (Y.unmasked i j) (fun n hn => hTime.trans hn.2)⟩

end QG.Scalar.Dynamics.Einstein
