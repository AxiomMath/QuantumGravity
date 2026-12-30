import QG.Scalar.Fields.Newton.Evolution.HighTemporalStep
import QG.Scalar.Fields.Newton.Evolution.HighRadialReplace

/-! The installed radial energy graph on the selected live rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- At the selected dates, the radial energy graph is approximated by the
radial image of the free graph plus the rows on the live list. -/
theorem high_live_radial {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {I : Set ℝ} {L d₀ : ℕ → ℝ} {y : ℕ → ℝ → Amp} {B : ℕ → Finset ℕ}
    {t : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) t U Q)
    (hL : Tendsto L atTop atTop) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    (hI : BroadIntervals c R₀.d.windows (L ∘ φ) (fun n => y (φ n) (s n)))
    (hLive : ∀ᶠ n in atTop,
      let l := L (φ n)
      let d := l * xNorm 0 (y (φ n) (s n))^2
      l^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ (φ n) ∧ d ∈ Icc (31/32*d₀ (φ n)) (33/32*d₀ (φ n)) ∧
        HighLive (c.mass*S.blocks.a) (d₀ (φ n)) (B (φ n)))
    (hGap : ∀ᶠ n in atTop,
      ‖L (φ n) • flux (y (φ n) (s n))‖ + 2*(L (φ n))^(9/10:ℝ) ≤
        L (φ n) * xNorm 0 (y (φ n) (s n))^2 + L (φ n) * t (φ n) (toAmp c (y (φ n) (s n))))
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hv : BroadInputs (base c) (L ∘ φ) R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let l := L (φ n)
      let f := toAmp c (y (φ n) (s n))
      let u : (before c σ).H.E := pulseLabFrame (base c) completedSectors l (l • f) (v n)
      let rows : completedHilbert.E :=
        ∑ i ∈ B (φ n), (trial.stages.rows S.design i : Op completedHilbert) u
      ∃ (w : completedHilbert.E) (z : (before c σ).H.E), Graph (base c).F.energy.operator u w ∧
        Graph (before c σ).F.energy.operator (F.radial u) z ∧
        ‖z - F.radial (w + rows)‖ ≤ (l^k)⁻¹*D n := by
  let l (n : ℕ) := L (φ n)
  let f (n : ℕ) := toAmp c (y (φ n) (s n))
  let a (n : ℕ) := l n * xNorm 0 (y (φ n) (s n))^2 + l n * t (φ n) (f n)
  have hTop := hL.comp hφ
  have hPrice : ∀ᶠ n in atTop, |a n| ≤ (l n)^2 := by
    obtain ⟨M, _, hM⟩ := hy.bounded
    have hHalf : 0 < (1/2:ℝ) := by norm_num
    filter_upwards [hM, hTop.eventually_ge_atTop (2*(M 0)^2),
      ((tendsto_rpow_atTop hHalf).comp hTop).eventually_ge_atTop 2,
      hTop.eventually_gt_atTop 0, hφ.eventually (h.scalar_price hL (1/2) hHalf), hs]
      with n hBound hSize hRoot hPos hVal hDate
    have hl : 0 < l n := hPos
    have hBound' : 2*xNorm 0 (y (φ n) (s n))^2 ≤ l n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) (hBound 0) 2) (by norm_num)).trans hSize
    have hScalar : 2*|t (φ n) (f n)| ≤ l n := calc
      _ ≤ 2*(l n)^(1/2:ℝ) := mul_le_mul_of_nonneg_left (hVal (s n) hDate) (by norm_num)
      _ ≤ (l n)^(1/2:ℝ)*(l n)^(1/2:ℝ) := mul_le_mul_of_nonneg_right hRoot (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
    change |l n * xNorm 0 (y (φ n) (s n))^2 + l n * t (φ n) (f n)| ≤ _
    rw [← mul_add, abs_mul, abs_of_pos hl, pow_two (l n)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hl.le
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [hBound', hScalar]
  have hReplace := high_radial_replace (a := a) R₀ hTop hy hI hGap hPrice
    (high_temporal_step S trial R₀ hFlat h hL hφ hs hy hI hLive) D v hv (k+1)
  filter_upwards [high_flat_shell S trial R₀ hFlat hTop hy hI hv (k+1),
    high_mass_miss_rows S.design trial.stages hTop hy hv (k+1), hReplace, hLive,
    hTop.eventually_ge_atTop 7, hv.1] with n hShell hMiss hReplace' hLive' hLarge hR
  intro l₀ f₀ u rows
  obtain ⟨hFloor, hD₀, hBand, hList⟩ := hLive'
  obtain ⟨S₀, hCard, hMem, _, w, g, hw, hg, hgN⟩ := hShell hFloor
  obtain ⟨z, hz, hzN⟩ := hReplace' g hg
  obtain ⟨inside, outside⟩ := hList.move hD₀ hBand
  dsimp only [Function.comp_apply] at hMem
  have hSubset : B (φ n) ⊆ S₀ := by
    intro i hi
    exact (hMem i).mpr (by constructor <;> linarith only [hD₀, hBand.1, (inside i hi).1, (inside i hi).2])
  let row (i : ℕ) : Op completedHilbert := trial.stages.rows S.design i
  let δ := ((l n)^(k+1))⁻¹*D n
  have hl : 0 < l n := (by norm_num : (0:ℝ) < 7).trans_le hLarge
  have hD := (norm_nonneg _).trans hR.2.2
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hMissNorm : ‖∑ i ∈ S₀ \ B (φ n), row i u‖ ≤ 5*δ := by
    calc
      _ ≤ ∑ i ∈ S₀ \ B (φ n), ‖row i u‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ S₀ \ B (φ n), δ := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi, hOut⟩ := Finset.mem_sdiff.mp hi
        exact hMiss hFloor i ((hMem i).mp hi).2 (outside i hOut)
      _ ≤ 5*δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hCount := (Finset.card_le_card (Finset.sdiff_subset (s := S₀) (t := B (φ n)))).trans hCard
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) hδ
  let q : completedHilbert.E := w + ∑ i ∈ B (φ n), row i u
  have hgLive : ‖g - q‖ ≤ 6*δ := by
    have hDiff : g - q = (g - (w + ∑ i ∈ S₀, row i u)) + ∑ i ∈ S₀ \ B (φ n), row i u := by
      rw [← Finset.sum_sdiff hSubset (f := fun i => row i u)]
      dsimp only [q]
      abel
    rw [hDiff]
    exact (norm_add_le _ _).trans ((add_le_add (show ‖g - (w + ∑ i ∈ S₀, row i u)‖ ≤ δ from hgN)
      hMissNorm).trans_eq (by ring))
  refine ⟨w, z, hw, hz, ?_⟩
  let gBefore : (before c σ).H.E := g
  let qBefore : (before c σ).H.E := q
  change ‖z - F.radial qBefore‖ ≤ ((l n)^k)⁻¹*D n
  calc
    _ ≤ ‖z - F.radial gBefore‖ + ‖F.radial gBefore - F.radial qBefore‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + 6*δ := by
      rw [← map_sub, F.radial.norm_map]
      exact add_le_add hzN hgLive
    _ = 7*δ := by ring
    _ ≤ l n*δ := mul_le_mul_of_nonneg_right hLarge hδ
    _ = _ := by dsimp only [δ]; rw [pow_succ]; field_simp [hl.ne']

end QG.Scalar.Fields
