import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows

/-! Remove the energy ceiling on the physical splitting series at fixed count. -/

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants}

/-- One physical row, retaining its exact count-cut series on every
energy window. There is no energy ceiling on the represented operator. -/
structure NewtonColourAt (w : SplittingWindows N c) (U : ℝ → ℕ → Op completedHilbert)
    (B : ℕ → Op completedHilbert) (keep : ℕ → Prop) [DecidablePred keep]
    (K : ℕ → Op completedHilbert) : Prop where
  window : ∀ D ≥ (0 : ℝ), ∀ n,
    let P : Op completedHilbert := (base c).F.energy.P (Iic D)
    NewtonColourWindowSum w U B keep D n (P * K n * P)
  strong : ∀ n v,
    let P (i : ℕ) : Op completedHilbert := (base c).F.energy.P (Iic (i : ℝ))
    Tendsto (fun i => (P i * K n * P i) v) atTop (𝓝 (K n v))
  symmetric : ∀ n m (u v : completedHilbert.E),
    finiteCount (base c) n u → finiteCount (base c) m v → ⟪K n u, v⟫_ℂ = ⟪u, K m v⟫_ℂ
  step : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
    finiteCount (base c) (n+1) (K n v) ∧ ‖K n v‖ ≤ 1 * ((n : ℝ)+1) * ‖v‖
  motion : ∀ n (M : RadialMotion),
    Function.Commute (Complex.I • K n : Op completedHilbert) (M.act (base c))

/-- Choose the stage floor before the schedule and the two profiles.
All four raw rows and both common rows use this same floor. -/
theorem newton_colour_rows (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows C R ρ w U →
      ∀ (B : ℕ → Op completedHilbert), (∀ i, NewtonColourMask c (B i)) →
      ∀ (keep : ℕ → Prop) [DecidablePred keep], ∃ K, NewtonColourAt w U B keep K := by
  filter_upwards [newton_colour_count_price C c R hρ hρ₀ hρ₁] with j₀ hPrices
  intro W w hW hd U hU B hB keep inst
  have hPrice := hPrices hW hd
  let E : Spectrum completedHilbert := (base c).F.energy
  let P (D : ℝ) := E.P (Iic D)
  choose T hSum hSym hStep hMotion using fun i : ℕ =>
    newton_colour_local_sum C c R hρ hρ₀ hρ₁ w i (Nat.cast_nonneg i) B hB keep (U i)
      (hU i (Nat.cast_nonneg i))
  have hWin (i n : ℕ) : NewtonColourWindowSum w U B keep i n (T i n) := hSum i n
  have hBound (n i : ℕ) : ‖T i n‖ ≤ (n : ℝ)+1 := by
    refine (hWin i n).norm_le fun s _ => ?_
    exact hPrice s i (Nat.cast_nonneg i) (U i)
      (hU i (Nat.cast_nonneg i)) B hB n
  have hComp (n i j : ℕ) (hij : i ≤ j) : P i * T j n * P i = T i n := by
    have h := hU.compress hB (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) (hWin j n)
    exact HasSum.unique h (hSum i n)
  choose K hLim hNorm hEq using fun n =>
    newton_colour_tower E (fun i => T i n) (by positivity : 0 ≤ (n : ℝ)+1) (hBound n) (hComp n)
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro D hD n
    obtain ⟨i,hi⟩ := exists_nat_ge D
    have h := hWin i n
    rw [← hEq n i] at h
    have hCut : P D * P i = P D := by
      unfold P
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_left.mpr (Iic_subset_Iic.mpr hi)]
    have hCut' : P i * P D = P D := by
      unfold P
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_right.mpr (Iic_subset_Iic.mpr hi)]
    have h' := hU.compress hB hD hi h
    change NewtonColourWindowSum w U B keep D n (P D * (P i * K n * P i) * P D) at h'
    rwa [← mul_assoc, ← mul_assoc, hCut, mul_assoc _ (P i), hCut'] at h'
  · intro n v
    exact (hLim n v).congr fun i => DFunLike.congr_fun (hEq n i).symm v
  · intro n m u v hu hv
    apply tendsto_nhds_unique ((hLim n u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)))
    exact ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (hLim m v)).congr
      fun i => (hSym i n m u v hu hv).symm
  · intro n v hv
    refine ⟨?_, (K n).le_of_opNorm_le (by rw [one_mul]; exact hNorm n) v⟩
    let Q := (base c).F.number.P (Iic ((n+1 : ℕ) : ℝ))
    apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp (hLim n v))
    exact (hLim n v).congr fun i => (hStep i n v hv).symm
  · intro n M v
    let f := M.act (base c)
    have hc (u : completedHilbert.E) :
        Tendsto (fun i => Complex.I • T i n u) atTop (𝓝 (Complex.I • K n u)) :=
      (hLim n u).const_smul _
    apply tendsto_nhds_unique (hc (f v))
    exact (((M.continuous_act (base c)).tendsto _).comp (hc v)).congr
      fun i => (hMotion i n M v).symm

end QG.Scalar.Fields
