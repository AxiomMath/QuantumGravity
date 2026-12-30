import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtract

/-! Individual graph limits of the actual owning-cell shell references. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private idealColourUncut_limit_of_cauchy_bound from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourUncutLimit

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- Each original shell has a strong limit on the order-253 graph, at a
rate uniform in the input vector for that shell. -/
theorem idealColourShell_limit
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (n : ℕ) :
    let E := idealColourEnergyPower S c
    ∃ (T : E.domain →ₗ[ℂ] H.E) (b : ℕ → ℝ),
      (∀ k, 0 ≤ b k) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ v : E.domain, Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T v))) ∧
      ∀ k (v : E.domain),
        ‖idealColourCutShell w S n (V k n) (v : H.E) - T v‖ ≤ b k * ‖E v‖ := by
  let E := (S.fock c.hbar).energy
  let J := idealColourEnergyPower S c
  let A (k : ℕ) := idealColourCutShell w S n (V k n)
  let u := 2*w.C₁
  let d (k : ℕ) : ℝ := (u+1)*((k:ℝ)+1)
  let x (k : ℕ) := d k - u
  have hu : 0 ≤ u := by dsimp only [u]; linarith [w.energy, c.quantum]
  have hd (k : ℕ) : 0 ≤ d k := by dsimp only [d]; positivity
  have hx (k : ℕ) : (k:ℝ) ≤ x k := by
    dsimp only [x, d]
    nlinarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) k)]
  have hx₀ (k : ℕ) : 0 ≤ x k := (Nat.cast_nonneg k).trans (hx k)
  have hD : Monotone d := fun _ _ hkl =>
    mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr hkl) 1) (by positivity)
  have hX : Tendsto x atTop atTop := tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  have hStable (k l : ℕ) (hkl : k ≤ l) :
      (A l).comp (E.P (Iic (x k))) = (A k).comp (E.P (Iic (x k))) := by
    have hEdge : x k+u/idealColourCutRadius w n ≤ d k := by
      dsimp only [x]
      linarith [div_le_self hu (idealColourCut_radius_one w n)]
    exact idealColourUncut_shell_restrict P R hρ hρ₀ hρ₁ w S n (hD hkl) (hd l)
      hEdge (V k n) (V l n) (hV k n) (hV l n)
  obtain ⟨C, hC, hPrice⟩ := idealColourUncut_shell_price P R hρ hρ₀ hρ₁ w S n
  have hBound (k : ℕ) (D : ℝ) (hD₀ : 0 ≤ D) :
      ‖(A k).comp (E.P (Iic D))‖ ≤ C*(1+D)^250 :=
    (hPrice (d k) D (hd k) hD₀ _ (hV k n)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+D) (by decide : 2 ≤ 250)) hC)
  let b (k : ℕ) := ((2:ℝ)^251*(2*C)) * (1+x k)⁻¹
  have hb (k : ℕ) : 0 ≤ b k := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 251) (by positivity))
      (inv_nonneg.mpr (by linarith [hx₀ k]))
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    have htop : Tendsto (fun k => 1+x k) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hX
    simpa only [b, Function.comp_def, mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp htop).const_mul ((2:ℝ)^251*(2*C))
  have hDiff (k l : ℕ) (hkl : k ≤ l) {v z : H.E} (hz : Graph J v z) :
      ‖A l v - A k v‖ ≤ b k * ‖z‖ := by
    let Δ := A l - A k
    have hCap (D : ℝ) (hD₀ : 0 ≤ D) :
        ‖Δ.comp (E.P (Iic D))‖ ≤ (2*C)*(1+D)^250 := by
      unfold Δ
      rw [ContinuousLinearMap.sub_comp]
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul, add_mul]
      exact add_le_add (hBound l D hD₀) (hBound k D hD₀)
    have hZero : Δ (E.P (Iic (x k)) v) = 0 :=
      sub_eq_zero.mpr (DFunLike.congr_fun (hStable k l hkl) v)
    have hSame := congrArg Δ (idealColourCut_energy_split E (x k) v)
    rw [map_add, hZero, zero_add] at hSame
    change ‖Δ v‖ ≤ _
    rw [← hSame]
    have hGraph : Graph (E.power (252 + ((1:ℕ):ℝ))) v z := by norm_num; exact hz
    simpa only [b, Nat.cast_one, Real.rpow_neg_one] using
      idealColourCut_energy_tail E Δ (by positivity : 0 ≤ 2*C) hCap (hx₀ k) 1 hGraph
  obtain ⟨T, hT, hRate⟩ := idealColourUncut_limit_of_cauchy_bound E A b hb₀ hDiff
  exact ⟨T, b, hb, hb₀, hT, fun k v => hRate k v ⟨v.property, rfl⟩⟩

/-- A pointwise limit of the individual reference shell has a graph bound
with separate coefficients on the two graph coordinates. -/
theorem idealColourShell_limit_norm
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (n : ℕ)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (idealColourEnergyPower S c).domain,
      Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T v))) :
    ∃ C ≥ (0 : ℝ), ∀ v : (idealColourEnergyPower S c).domain,
      ‖T v‖ ≤ ‖idealColourCutShell w S n (V 0 n)‖ * ‖(v : H.E)‖ + C * ‖idealColourEnergyPower S c v‖ := by
  obtain ⟨L, b, hb, _, hL, hRate⟩ := idealColourShell_limit P R hρ hρ₀ hρ₁ w S V hV n
  refine ⟨b 0, hb 0, fun v => ?_⟩
  let A := idealColourCutShell w S n (V 0 n)
  have he := tendsto_nhds_unique (hT v) (hL v)
  rw [he]
  calc
    ‖L v‖ = ‖A (v : H.E) - (A (v : H.E) - L v)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A (v : H.E)‖ + ‖A (v : H.E) - L v‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (A.le_opNorm _) (hRate 0 v)

/-- The sum of the individual limits is the already existing colour-prefix limit. -/
theorem idealColourShell_sum_eq_prefix (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ n (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T n v)))
    (i : Fin 2) (M : ℕ) (L : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hL : ∀ v : (idealColourEnergyPower S c).domain,
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (L v))) :
    ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, T n = L := by
  ext v
  rw [LinearMap.sum_apply]
  refine tendsto_nhds_unique ?_ (hL v)
  simpa only [idealColourCutReferencePrefix, sum_apply] using
    (tendsto_finsetSum (wickVertexDyadic_colourBlockPrefix w.d i M) (fun n _ => hT n v))

end QG.Scalar.Dynamics.Radiation
