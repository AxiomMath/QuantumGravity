import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourShellLimit

/-! Scale-sensitive bound for one shell on the laboratory input window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private idealColourCut_row_price idealColourCut_row_unique from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The small row uses just the ceiling of its energy compression divided by
the shell edge. Its projected signed shell agrees with a reference compression
as soon as the transferred input window fits inside the small compression. -/
private theorem idealColourShell_small_restrict
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) {d d' x : ℝ}
    (hd : d ≤ d') (hx : x + 2*w.C₁/idealColourCutRadius w n ≤ d)
    (U V : Op H)
    (hU : let k := ⌈d / idealColourCutEdge w n⌉₊
      IdealColourCutRow P R ρ w S d n k (fun a => if a ≤ k then 1 else 0) U)
    (hV : IdealColourCutRow P R ρ w S d' n (idealColourCutReferenceCap w d' n)
      (idealColourCutReferenceProfile w d' n) V)
    (hTransfer : let E := (S.fock c.hbar).energy
      (E.P (Iic (x + 2*w.C₁/idealColourCutRadius w n))).comp
        ((idealColourCutShell w S n V).comp (E.P (Iic x))) =
      (idealColourCutShell w S n V).comp (E.P (Iic x))) :
    let Q := (S.fock c.hbar).energy.P (Iic x)
    (idealColourCutShell w S n V).comp Q = (idealColourCutShell w S n U).comp Q := by
  let E := (S.fock c.hbar).energy
  let r := idealColourCutRadius w n
  let e := idealColourCutEdge w n
  let k := ⌈d/e⌉₊
  let F (a : ℕ) : ℝ := if a ≤ k then 1 else 0
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have he : 0 < e := idealColourCut_edge_pos w n
  have hc : 0 ≤ w.C₁ := by linarith [w.energy, c.quantum]
  have hk : k ≤ idealColourCutReferenceCap w d' n :=
    (Nat.ceil_mono (div_le_div_of_nonneg_right hd he.le)).trans (le_max_left _ _)
  have hAgree (a : ℕ) (ha : (a : ℝ) < (k : ℝ)+1) :
      F a = idealColourCutReferenceProfile w d' n a := by
    have hlt : a < k+1 := by exact_mod_cast ha
    have hle : a ≤ k := Nat.lt_succ_iff.mp hlt
    simp only [F, idealColourCutReferenceProfile, ite_eq_left hle, ite_eq_left (hle.trans hk)]
  have hFloor : d < e*((k : ℝ)+1+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp ((Nat.le_ceil (d/e)).trans_lt (by linarith))
  have hComp := wickVertexDyadic_projectedReferenceCompatibility P c R ρ hr
    (idealColourCut_stage w n).1 (w.I n) (w.meets n) S k _ F _
    (fun a => by dsimp only [F]; split <;> simp)
    (fun _ ha => ite_eq_right (not_le.mpr ha))
    (idealColourCut_reference_bounded w d' n) (idealColourCut_reference_cutoff w d' n)
    hAgree (w.C₁/r) (w.C₂/r^2) hd hFloor U V hU hV
  let A := E.P (Iic d)
  let Q := E.P (Iic x)
  have hWide : A.comp ((idealColourCutShell w S n V).comp Q) =
      (idealColourCutShell w S n V).comp Q := by
    have hOut := hTransfer
    rw [← hOut, ← ContinuousLinearMap.comp_assoc, (wickVertexDyadic_windowAbsorb E hx).1]
  have hx' : x ≤ d := (le_add_of_nonneg_right (div_nonneg (by positivity) hr.le)).trans hx
  exact wickVertexDyadic_windowApplication E _ _ hx' hWide hComp

/-- On inputs with laboratory energy at most `D/r`, each individual shell
costs at most `K ℓ^122 r⁻¹ D^(3/2)`, with one `K` for all original shells. -/
theorem idealColourShell_window_price
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n))
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ n (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T n v))) :
    ∃ K ≥ (0 : ℝ), ∀ n D, 1 ≤ D →
      ∀ v : (idealColourEnergyPower S c).domain,
        let r := idealColourCutRadius w n
        let ℓ := wickVertexDyadicStageLength (w.J n)
        (S.fock c.hbar).energy.P (Iic (D/r)) (v : H.E) = (v : H.E) →
        ‖T n v‖ ≤ K*ℓ^122*r⁻¹*D^(3/2 : ℝ)*‖(v : H.E)‖ := by
  obtain ⟨A, hA, hRows⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
  let u := 2*w.C₁
  let B := 1+u
  let C := 24*B/c.hbar+2
  have hu : 0 ≤ u := by dsimp only [u]; linarith [w.energy, c.quantum]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity [c.quantum]
  refine ⟨A * Real.sqrt C * B, by positivity, ?_⟩
  intro n D hD v r ℓ hv
  let E := (S.fock c.hbar).energy
  let e := idealColourCutEdge w n
  let d := (D+u)/r
  let k := ⌈d/e⌉₊
  let F (a : ℕ) : ℝ := if a ≤ k then 1 else 0
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w n).1
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have he : 0 < e := idealColourCut_edge_pos w n
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  obtain ⟨U, hU, hPrice, _⟩ := hRows n d hd k F
    (fun a => by dsimp only [F]; split <;> simp) (fun _ ha => ite_eq_right (not_le.mpr ha))
  let d' (j : ℕ) : ℝ := (u+1)*((j:ℝ)+1)
  have hTop : Tendsto d' atTop atTop := tendsto_atTop_mono (fun j => by
    dsimp only [d']
    nlinarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) j)]) tendsto_natCast_atTop_atTop
  have hStable : ∀ᶠ j in atTop, idealColourCutShell w S n (V j n) (v : H.E) =
      idealColourCutShell w S n U (v : H.E) := by
    filter_upwards [hTop (eventually_ge_atTop d)] with j hj
    have hj₀ : 0 ≤ d' j := hd.trans hj
    obtain ⟨W, hW, _, hTransfer⟩ := hRows n (d' j) hj₀ _ _
      (idealColourCut_reference_bounded w (d' j) n) (idealColourCut_reference_cutoff w (d' j) n)
    rw [idealColourCut_row_unique hW (hV j n)] at hTransfer
    have hCut : D/r + 2*w.C₁/r ≤ d := by dsimp only [d, u]; rw [← add_div]
    have hComp := idealColourShell_small_restrict P R ρ w S n hj hCut U (V j n) hU (hV j n)
      (hTransfer (D/r))
    have hEq := DFunLike.congr_fun hComp (v : H.E)
    simpa only [ContinuousLinearMap.comp_apply, hv] using hEq
  have hSame : T n v = idealColourCutShell w S n U (v : H.E) :=
    tendsto_nhds_unique (hT n v) (tendsto_const_nhds.congr' (hStable.mono fun _ h => h.symm))
  have hDu : D+u ≤ B*D := by dsimp only [B]; nlinarith [mul_nonneg hu (sub_nonneg.mpr hD)]
  have heq : d/e = (24/c.hbar)*(D+u)*ℓ := by
    change (D+u)/r/(c.hbar/(24*r*ℓ)) = _
    field_simp [hr.ne', c.quantum.ne']
  have hFactor : (k : ℝ)+1 ≤ C*ℓ*D := by
    have hCeil : (k : ℝ) < d/e+1 := Nat.ceil_lt_add_one (div_nonneg hd he.le)
    have hℓD : 1 ≤ ℓ*D := one_le_mul_of_one_le_of_one_le hℓ hD
    have hProd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDu (show 0 ≤ 24/c.hbar by positivity [c.quantum])) hℓ₀
    calc
      _ ≤ d/e+2 := by linarith
      _ = (24/c.hbar)*(D+u)*ℓ+2 := by rw [heq]
      _ ≤ (24/c.hbar)*(B*D)*ℓ+2*(ℓ*D) := by linarith
      _ = _ := by dsimp only [C]; ring
  have hRoot : Real.sqrt ((k : ℝ)+1) ≤ Real.sqrt C * ℓ * Real.sqrt D := by
    calc
      _ ≤ Real.sqrt (C*ℓ*D) := Real.sqrt_le_sqrt hFactor
      _ = Real.sqrt C * Real.sqrt ℓ * Real.sqrt D := by rw [Real.sqrt_mul (mul_nonneg hC hℓ₀), Real.sqrt_mul hC]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨hℓ₀, by nlinarith [mul_nonneg hℓ₀ (sub_nonneg.mpr hℓ)]⟩)
        (Real.sqrt_nonneg C)) (Real.sqrt_nonneg D)
  have hdBound : d ≤ B*D/r := div_le_div_of_nonneg_right hDu hr.le
  have hPow : Real.sqrt D * D = D^(3/2 : ℝ) := by
    calc
      Real.sqrt D * D = D^(1/2 : ℝ) * D^(1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hD)]; norm_num
  calc
    ‖T n v‖ = ‖idealColourCutShell w S n U (v : H.E)‖ := congrArg norm hSame
    _ ≤ ‖idealColourCutShell w S n U‖ * ‖(v : H.E)‖ := (idealColourCutShell w S n U).le_opNorm _
    _ ≤ (A*ℓ^121*Real.sqrt ((k : ℝ)+1)*d)*‖(v : H.E)‖ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
    _ ≤ (A*ℓ^121*(Real.sqrt C*ℓ*Real.sqrt D)*(B*D/r))*‖(v : H.E)‖ := by gcongr
    _ = _ := by
      rw [show ℓ^122 = ℓ^121*ℓ by rw [← pow_succ], ← hPow, div_eq_mul_inv]
      ring

end QG.Scalar.Dynamics.Radiation
