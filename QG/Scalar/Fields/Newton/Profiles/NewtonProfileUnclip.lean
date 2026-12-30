import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourDyadicCount

/-! Removal of the input number projection on each actual dated Newton shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral Canonical.RadialDelay
open Scattering.RadialRegistration (base)

set_option autoImplicit false

private theorem profile_dyadic_unclip {c : Constants} (T : Op completedHilbert)
    (hPrice : ∀ m (x : completedHilbert.E), finiteCount (base c) m x →
      ‖T x‖ ≤ ((m : ℝ) + 1) * ‖x‖)
    (n : ℕ) (u : completedHilbert.E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : let E : Spectrum completedHilbert := (base c).F.number
      ∀ k : ℕ, ‖u - E.P (Iic ((2^k * n : ℕ) : ℝ)) u‖ ≤ δ * (1/4 : ℝ)^k) :
    ‖T ((base c).F.number.P (Iic (n : ℝ)) u) - T u‖ ≤ 8 * ((n : ℝ) + 1) * δ := by
  let E : Spectrum completedHilbert := (base c).F.number
  let cut (k : ℕ) := E.P (Iic ((2^k * n : ℕ) : ℝ)) u
  let M := 4 * ((n : ℝ) + 1) * δ
  have hCount (k : ℕ) : finiteCount (base c) (2^k * n) (cut k) := by
    change (E.P (Iic ((2^k * n : ℕ) : ℝ)) * E.P (Iic ((2^k * n : ℕ) : ℝ))) u = cut k
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hError (k : ℕ) : ‖u - cut k‖ ≤ δ * (1/4 : ℝ)^k := hTail k
  have hStep (k : ℕ) : dist (T (cut k)) (T (cut (k + 1))) ≤ M * (1/2 : ℝ)^k := by
    let N := 2^(k + 1) * n
    have hCurrent : finiteCount (base c) N (cut k) :=
      finiteCount_mono
        (Nat.mul_le_mul_right n (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.le_succ k)))
        (hCount k)
    have hNext : finiteCount (base c) N (cut (k + 1)) := hCount (k + 1)
    have hCountDiff : finiteCount (base c) N (cut k - cut (k + 1)) := by
      let P : Op completedHilbert := E.P (Iic (N : ℝ))
      change P (cut k) = cut k at hCurrent
      change P (cut (k + 1)) = cut (k + 1) at hNext
      change P (cut k - cut (k + 1)) = cut k - cut (k + 1)
      rw [map_sub, hCurrent, hNext]
    have hDiff : ‖cut k - cut (k + 1)‖ ≤ 2 * δ * (1/4 : ℝ)^k := by
      calc
        _ ≤ ‖cut k - u‖ + ‖u - cut (k + 1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ * (1/4 : ℝ)^k + δ * (1/4 : ℝ)^(k + 1) := by
          rw [norm_sub_rev (cut k) u]
          exact add_le_add (hError k) (hError (k + 1))
        _ ≤ _ := by
          rw [pow_succ]
          nlinarith only [mul_nonneg hδ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) k)]
    have hIndex : (N : ℝ) + 1 ≤ 2 * (2 : ℝ)^k * ((n : ℝ) + 1) := by
      dsimp only [N]
      push_cast
      rw [pow_succ]
      have hPow : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith only [hPow]
    rw [dist_eq_norm, ← map_sub]
    calc
      _ ≤ ((N : ℝ) + 1) * ‖cut k - cut (k + 1)‖ := hPrice N _ hCountDiff
      _ ≤ (2 * (2 : ℝ)^k * ((n : ℝ) + 1)) * (2 * δ * (1/4 : ℝ)^k) :=
        mul_le_mul hIndex hDiff (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (1/2 : ℝ)^k = (2 : ℝ)^k * (1/4 : ℝ)^k by rw [← mul_pow]; norm_num]
        dsimp only [M]
        ring
  have hCut : Tendsto cut atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hNull : Tendsto (fun k : ℕ => δ * (1/4 : ℝ)^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
          (by norm_num)).const_mul δ
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hNull
    rw [dist_eq_norm, norm_sub_rev]
    exact hError k
  have hLimit : Tendsto (fun k => T (cut k)) atTop (𝓝 (T u)) :=
    (T.continuous.tendsto u).comp hCut
  have hTel := dist_le_of_le_geometric_of_tendsto₀ (1/2) M (by norm_num) hStep hLimit
  rw [dist_eq_norm, show cut 0 = E.P (Iic (n : ℝ)) u by simp [cut]] at hTel
  exact hTel.trans_eq (by dsimp only [M]; ring)

/-- At a sufficiently late scheduled stage, each actual dated shell
admits the uncut scaled, displaced input with the stated norm error.
The estimate is uniform in the shell and in the energy ceiling. -/
theorem newton_profile_unclip {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows C R ρ w U →
        ∀ᶠ L : ℝ in atTop, ∀ D ≥ (0 : ℝ),
          ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
            normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
            ∀ {v : completedHilbert.E},
              (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^3) →
              let Q : Op completedHilbert := (base c).F.number.P (Iic (⌈L^4⌉₊ : ℝ))
              let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
              ∀ i : ℕ, let T := w.datedShell completedSectors (U D) i
                ‖T (Q u) - T u‖ ≤ L^(-9/8 : ℝ) := by
  filter_upwards [newton_colour_count_price C c R hρ hρ₀ hρ₁] with j₀ hPrices
  intro W w hW hd U hU
  filter_upwards [eventually_ge_atTop (1 : ℝ), QG.Scalar.Laboratory.newton_colour_dyadic_count c,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_ge_atTop (24 : ℝ)]
    with L hL hDyadic hLarge
  intro D hD f hf hfWeights hWeight v hv Q u i T
  have hLpos := zero_lt_one.trans_le hL
  let n := ⌈L^4⌉₊
  let δ := L^(-21/4 : ℝ)
  let α : ℂ := (L^(-11/4 : ℝ) : ℝ)
  have hαPos : 0 < L^(-11/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hαNorm : ‖α‖ = L^(-11/4 : ℝ) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg hαPos.le)
  have hGraph : (completedSectors.jointEnergy c.hbar 1).graphBound 16
      (α • v) (L^(1/4 : ℝ)) := by
    obtain ⟨z, hz, hzNorm⟩ := hv
    refine ⟨α • z, graphMem.mpr (((completedSectors.jointEnergy c.hbar 1).power 16).graph.smul_mem
      α (graphMem.mp hz)), ?_⟩
    rw [norm_smul, hαNorm]
    calc
      _ ≤ L^(-11/4 : ℝ) * L^3 := mul_le_mul_of_nonneg_left hzNorm hαPos.le
      _ = _ := by rw [← Real.rpow_natCast L 3, ← Real.rpow_add hLpos]; norm_num
  let E : Spectrum completedHilbert := (base c).F.number
  let u₀ := completedSectors.scaling L (completedSectors.displacement (L • f) (α • v))
  have hu₀ : u₀ = α • u := by simp only [u₀, u, map_smul]
  have hTail (k : ℕ) : ‖u - E.P (Iic ((2^k * n : ℕ) : ℝ)) u‖ ≤ δ * (1/4 : ℝ)^k := by
    have h := hDyadic hf hfWeights hWeight hGraph k
    change ‖u₀ - E.P (Iic ((2^k * n : ℕ) : ℝ)) u₀‖ ≤ (L^8)⁻¹ * (1/4 : ℝ)^k at h
    rw [hu₀, map_smul, ← smul_sub, norm_smul, hαNorm] at h
    have hInv : (L^(-11/4 : ℝ))⁻¹ = L^(11/4 : ℝ) := by
      rw [← Real.rpow_neg hLpos.le]
      norm_num
    calc
      _ ≤ ((L^8)⁻¹ * (1/4 : ℝ)^k) / L^(-11/4 : ℝ) :=
        (le_div_iff₀ hαPos).mpr (by simpa only [mul_comm] using h)
      _ = _ := by
        rw [div_eq_mul_inv, hInv, mul_right_comm, ← Real.rpow_natCast L 8,
          ← Real.rpow_neg hLpos.le, ← Real.rpow_add hLpos]
        norm_num [δ]
  have hPrice (m : ℕ) (x : completedHilbert.E) (hx : finiteCount (base c) m x) :
      ‖T x‖ ≤ ((m : ℝ) + 1) * ‖x‖ := by
    have h := hPrices hW hd ({i} : Finset ℕ) D hD (U D) (hU D hD)
      (fun _ => 1) (fun _ => NewtonColourMask.one c) m x hx
    dsimp only [T, SplittingWindows.datedShell]
    simpa only [Finset.sum_singleton, one_mul, mul_one] using h
  have hCountBound : (n : ℝ) + 1 ≤ 3 * L^4 := by
    have hCeil : (n : ℝ) < L^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hCeil, one_le_pow₀ hL (n := 4)]
  calc
    ‖T (Q u) - T u‖ ≤ 8 * ((n : ℝ) + 1) * δ :=
      profile_dyadic_unclip T hPrice n u (Real.rpow_nonneg hLpos.le _) hTail
    _ ≤ 8 * (3 * L^4) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCountBound (by norm_num))
        (Real.rpow_nonneg hLpos.le _)
    _ = 24 * L^(-5/4 : ℝ) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast L 4, ← mul_assoc (8 : ℝ) 3, mul_assoc,
        ← Real.rpow_add hLpos]
      norm_num
    _ ≤ L^(1/8 : ℝ) * L^(-5/4 : ℝ) := mul_le_mul_of_nonneg_right hLarge
      (Real.rpow_nonneg hLpos.le _)
    _ = _ := by rw [← Real.rpow_add hLpos]; norm_num

end QG.Scalar.Fields
