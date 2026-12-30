import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalExpShell
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalPrefix

/-! Uniform signed exponential commutators for the bounded prefixes of
the chosen inner rotation. The floor is set before the physical clock. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

private theorem local_exp_price {ħ C K r ℓ m d : ℝ} (hħ : 0 < ħ) (hC : 0 < C)
    (hK : 0 ≤ K) (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) (hd : 0 < d) :
    let w := 2*(C/r)
    let e := ħ/(24*r*ℓ)
    let δ := K * ℓ^120 * r⁻¹ * Real.sqrt (m+1)
    72 * δ * w * Real.exp (2*w) * (ℓ/e) * d ≤
      (72*K*(48*C/ħ)*Real.exp (4*C)) * (ℓ^122 * Real.sqrt (m+1)/r) * d := by
  intro w e δ
  have hr₀ := zero_lt_one.trans_le hr
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hExp : Real.exp (2*w) ≤ Real.exp (4*C) :=
    Real.exp_le_exp.mpr (by dsimp only [w]; linarith only [div_le_self hC.le hr])
  have hRatio : w * (ℓ/e) = (48*C/ħ)*ℓ^2 := by
    unfold w e
    field_simp
    ring
  calc
    _ ≤ 72 * δ * w * Real.exp (4*C) * (ℓ/e) * d := by
      have he : 0 < e := by dsimp [e]; positivity
      have hw : 0 < w := by dsimp [w]; positivity
      have hδ : 0 ≤ δ := by dsimp [δ]; positivity
      gcongr
    _ = 72 * δ * (w * (ℓ/e)) * Real.exp (4*C) * d := by ring
    _ = _ := by rw [hRatio]; unfold δ; ring

/-- The literal square-block row at prefix M and energy clip j. -/
def newtonLocalPrefix {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op completedHilbert) (i : Fin 2) (M j : ℕ) : Op completedHilbert :=
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
    wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
      (U i j n + (U i j n).adjoint)

/-- The power-122 cap price suffices uniformly on both square-block
colours, both signs and all truncations. It depends on the cube and
physical constants before selecting any particular splitting windows. -/
theorem newton_local_exp (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {q : ℕ} {ε : ℝ} (Z : Choice c C q ε j₀ W)
      (U : Fin 2 → ℕ → ℕ → Op completedHilbert),
      let w := Z.window
      let r (n : ℕ) := (2 : ℝ)^(w.d+n)
      let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
      let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
      (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c (ramp c) (profile c) (r n) (ℓ n) (w.I n)
          completedSectors (w.cap n) (w.F n) (D j) u v) →
      ∀ᶠ d : ℝ in atTop, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let F : Op completedHilbert := (base c).F.energy.bounded (newtonColourWeight d σ)
        ∀ (i : Fin 2) (M j : ℕ) (v : completedHilbert.E),
          let A := newtonLocalPrefix w U i M j
          ‖F (A v) - A (F v)‖ ≤ (c.hbar*d/2000) * ‖F v‖ := by
  obtain ⟨K,hK,annular⟩ := wickVertexDyadic_projectedWindow_annularBound C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
  let a := 2*c.hbar+1
  let R := 72*K*(48*a/c.hbar)*Real.exp (4*a)
  let B := (c.hbar/2000)/(288*R+1)
  have hħ := c.quantum
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have budget : 288 * R * B ≤ c.hbar/2000 := by
    calc
      _ ≤ (288*R+1)*B := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB.le
      _ = _ := mul_div_cancel₀ _ (by positivity : 288*R+1 ≠ 0)
  obtain ⟨j₁,_,cap⟩ := wickVertexDyadic_graphStage_uniform 122 hB
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop j₁] with j₀ hFloor
  intro W q ε Z U w r ℓ D hU
  have hA : w.C₁ = a := Z.scheduled.energy
  have h₁ : 0 < w.C₁ := hA.symm ▸ ha
  have h₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos hħ)).trans_le w.square
  have hr (n : ℕ) : 2 ≤ r n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ w.d+n from (by decide : 1 ≤ 25) |>.trans (Z.start.trans (Nat.le_add_right _ _)))
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice ((by norm_num : (1:ℝ) ≤ 2).trans (hr n)) (w.stage n).1
      (w.stage n).2).1
  have hCap (n : ℕ) : ℓ n^122 * Real.sqrt ((w.cap n : ℝ)+1)/r n ≤ B := by
    have hj : j₁ ≤ w.J n := by
      rw [show w.J n = _ from Z.scheduled.index n]
      exact hFloor.trans (Nat.cast_le.mpr (((Z.scheduled.start _).mp (Nat.le_add_right _ _)).2))
    refine cap (hr n) hj (w.stage n).2 ?_
    have h := Nat.cast_le (α := ℝ).mpr (Z.scheduled.cap_bound n)
    push_cast at h
    refine h.trans ?_
    rw [mul_assoc]
    have hJ : 0 < w.J n := (by norm_num : (0:ℝ) < 3).trans_le (w.stage n).1
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  filter_upwards [eventually_ge_atTop (2*w.C₁)] with d hLarge
  intro σ hσ F i M j v A
  have hd := (mul_pos (by norm_num : (0 : ℝ) < 2) h₁).trans_le hLarge
  let S := completedSectors
  let s := wickVertexDyadic_colourBlockPrefix w.d i M
  let T (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar
    (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  let Y (n : ℕ) := wickVertexDyadic_energyWeight S c.hbar (r n) (ℓ n)
  have hSum := wickVertexDyadic_relativeSum s T Y F
    (show 0 ≤ R * B * d by positivity) (by norm_num : (0:ℝ) ≤ 288)
    (wickVertexDyadic_energyWeight_bessel S w.d ℓ (fun n => zero_lt_one.trans_le (hℓ n))
      c.hbar hħ.le s) ?_ v
  · refine hSum.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      R*B*d*288 = 288*R*B*d := by ring
      _ ≤ c.hbar/2000*d := mul_le_mul_of_nonneg_right budget hd.le
      _ = _ := by ring
  · intro n _ x y
    have hr₁ := (by norm_num : (1:ℝ) ≤ 2).trans (hr n)
    have hr₀ := zero_lt_one.trans_le hr₁
    have hℓ₀ := zero_lt_one.trans_le (hℓ n)
    have hD : 0 ≤ D j := by dsimp [D]; positivity
    let δ := K * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((w.cap n : ℝ)+1)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have he := div_pos h₁ hr₀
    have hs := div_pos h₂ (sq_pos_of_pos hr₀)
    have form (u z : completedHilbert.E) : ‖⟪u,T n z⟫_ℂ‖ ≤ δ *
        (‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) (D j) u‖ *
         ‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) (D j) z‖) := by
      rw [wickVertexDyadic_clippedCountWeight_norm S hħ hr₀ hℓ₀,
        wickVertexDyadic_clippedCountWeight_norm S hħ hr₀ hℓ₀]
      exact annular hr₀ (hℓ n) (w.I n) (w.meets n) S hD (w.cap n) (w.F n) (w.bounded n)
        (U i j n) (hU i j n) _ _ u z
    have hw : 2*(w.C₁/r n) ≤ d :=
      (mul_le_mul_of_nonneg_left (div_le_self h₁.le hr₁) (by norm_num : (0:ℝ) ≤ 2)).trans hLarge
    refine (newton_local_exp_shell S hħ hr₀ (hℓ n) hD (mul_pos (by norm_num) he)
      (T n) hδ form (wickVertexShellOrdered_transfer S c.hbar he hs
        (wickVertexDyadic_physicalSymmetry S (U i j n + (U i j n).adjoint))).1
        hd hw hσ x y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    apply (local_exp_price (m := w.cap n) hħ h₁ hK hr₁ (hℓ n) hd).trans
    rw [hA]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCap n) hR) hd.le

end QG.Scalar.Laboratory
