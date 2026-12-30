import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadCompression
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCount
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows

/-! The cubic price of an actual shell missed by the centre. The incident
annular count can be zero, and there is no cutoff on the total count. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {G : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert}

/-- Uniform in the energy compression, including the two ordered
energy averages and the symmetry projection on the signed row. -/
theorem broad_arbitrary_cap (C : WickVertexCubeFamily N) (G : WickShellRamp)
    (w : SplittingWindows N c)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {D h A : ℝ}, 0 ≤ D → 0 ≤ A →
    ∀ (i cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → ∀ V : Op completedHilbert,
      (∀ x y, ⟪x, V y⟫_ℂ = wickVertexDyadic_windowForm C c G ρ ((2:ℝ)^(w.d+i))
        (wickVertexDyadicStageLength (w.J i)) (w.I i) completedSectors cap F D x y) →
        let s := (2:ℝ)^(w.d+i)
        let u := wickVertexDyadicStageLength (w.J i)
        let e := c.hbar/(24*s*u)
        h < e → ∀ {v}, BroadHighCap (base c) h A v →
          ‖w.datedShell completedSectors (fun _ => V) i v‖ ≤
            K*u^120*s⁻¹*(A/e)^(3/2:ℝ)*‖v‖ := by
  obtain ⟨K,hK,hCost⟩ := broad_raw_compression C c G hρ hρ₀ hρ₁
  let B := (∫ t, ‖wickVertexPlateauWindow t‖)^2
  have hB : 0 ≤ B := sq_nonneg _
  refine ⟨B*K,mul_nonneg hB hK,?_⟩
  intro D h A hD hA i cap F hF V hV s u e hEdge v hv
  let a := A/e
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hu : 1 ≤ u := (wickVertexDyadic_stagePrice hs (w.stage i).1 (w.stage i).2).1
  have hs' := zero_lt_one.trans_le hs
  have hu' := zero_lt_one.trans_le hu
  have he : 0 < e := div_pos c.quantum (by positivity)
  have ha : 0 ≤ a := div_nonneg hA he.le
  let q := ⌊a⌋₊
  let M := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s u)
    (wickVertexDyadic_annulus_measurable s u)).spectral completedSectors
  let P := M.P (Iic (q:ℝ))
  have hP : P v = v := by
    have hv' : M.P (Iic a) v = v :=
      BroadHighCap.count (x := base c) completedSectors rfl (s := s) (ℓ := u) hs' hu' hEdge hv
    rw [broad_count_floor completedSectors s u ha] at hv'
    exact hv'
  let T := V + V.adjoint
  let J := w.datedShell completedSectors (fun _ => V) i
  have hComp : J.comp P = wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/s)
      (w.C₂/s^2) (T.comp P) :=
    broad_projectedShell_compression completedSectors c.hbar (w.C₁/s) (w.C₂/s^2) s u T (q:ℝ)
  have hRaw : ‖T.comp P‖ ≤ K*u^120*s⁻¹*((q:ℝ)^(3/2:ℝ)) :=
    hCost hs' hu (w.I i) (w.meets i) completedSectors hD cap F hF V hV q
  have hNorm : ‖J.comp P‖ ≤ B*K*u^120*s⁻¹*a^(3/2:ℝ) := calc
    _ ≤ B*‖T.comp P‖ := by
      rw [hComp]
      exact wickVertexDyadic_projectedShell_norm completedSectors c.hbar (w.C₁/s) (w.C₂/s^2) _
    _ ≤ B*(K*u^120*s⁻¹*((q:ℝ)^(3/2:ℝ))) := mul_le_mul_of_nonneg_left hRaw hB
    _ = B*K*u^120*s⁻¹*((q:ℝ)^(3/2:ℝ)) := by ring
    _ ≤ B*K*u^120*s⁻¹*a^(3/2:ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.floor_le ha) (by norm_num)) (by positivity)
  have hbound := (J.comp P).le_of_opNorm_le hNorm v
  change ‖J (P v)‖ ≤ _ at hbound
  rw [hP] at hbound
  exact hbound

theorem broad_dated_cap (hU : NewtonColourWindows C G ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {D h A : ℝ}, 0 ≤ D → 0 ≤ A →
    ∀ i : ℕ, let s := (2:ℝ)^(w.d+i)
             let u := wickVertexDyadicStageLength (w.J i)
             let e := c.hbar/(24*s*u)
             h < e → ∀ {v}, BroadHighCap (base c) h A v →
               ‖w.datedShell completedSectors (U D) i v‖ ≤
                 K*u^120*s⁻¹*(A/e)^(3/2:ℝ)*‖v‖ := by
  obtain ⟨K,hK,hCost⟩ := broad_arbitrary_cap C G w hρ hρ₀ hρ₁
  exact ⟨K,hK,fun hD hA i => hCost hD hA i (w.cap i) (w.F i) (w.bounded i) _ (hU _ hD i)⟩

/-- All dyads of radius at most L^.98 miss the centre above L^.01/L.
Only the energy lying beyond that frequency enters the cost. -/
theorem broad_dated_missed (hU : NewtonColourWindows C G ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ l : ℝ in atTop, ∀ {D R : ℝ}, 0 ≤ D → 1 ≤ R →
    ∀ i : ℕ, (2:ℝ)^(w.d+i) ≤ l^(98/100:ℝ) →
    ∀ {v}, BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) v →
      ‖w.datedShell completedSectors (U D) i v‖ ≤ l^(-98/100:ℝ)*R^(3/2:ℝ)*‖v‖ := by
  obtain ⟨K,hK,cost⟩ := broad_dated_cap hU hρ hρ₀ hρ₁
  filter_upwards [eventually_gt_atTop (0:ℝ),broad_radius_price c K hK] with l hl price
  intro D R hD hR i hi v hv
  have hs : 1 ≤ (2:ℝ)^(w.d+i) := one_le_pow₀ (by norm_num)
  obtain ⟨hEdge,hPrice⟩ := price hs hi (w.stage i).1 (w.stage i).2 hR
  have hA : 0 ≤ l^(1/100:ℝ)*R/l := by positivity [zero_lt_one.trans_le hR]
  exact (cost hD hA i hEdge hv).trans (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))

end QG.Scalar.Dynamics.Radiation
