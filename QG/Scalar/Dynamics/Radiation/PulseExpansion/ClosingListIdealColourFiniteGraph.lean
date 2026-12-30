import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

/-! Scaled energy graph prices before either limit of an old colour. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open private exponentialGroup exponentialAction from QG.Scalar.Fields.Operators.PlateauFit
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {c : Constants}

/-- The literal energy-compressed prefix on the original square-block
windows, with the original projected rows and no additional cutoff. -/
def idealColourFinitePrefix {N : ℕ} (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (i : Fin 2) (M k : ℕ) : Op H :=
  ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
    wickVertexDyadic_projectedShell S c.hbar (w.C₁/(2 : ℝ)^(w.d+n))
      (w.C₂/((2 : ℝ)^(w.d+n))^2) (U i k n + (U i k n).adjoint)

theorem idealColourFinitePrefix_selfAdjoint {N : ℕ} (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (i : Fin 2) (M k : ℕ) :
    IsSelfAdjoint (idealColourFinitePrefix w S U i M k) := by
  unfold idealColourFinitePrefix
  rw [IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
    (w.C₁/(2 : ℝ)^(w.d+n)) (w.C₂/((2 : ℝ)^(w.d+n))^2) _ ?_
  change star (U i k n + star (U i k n)) = U i k n + star (U i k n)
  rw [star_add, star_star, add_comm]

/-- The finite generator uses the same signed physical time as the
installed old colour. -/
def idealColourFiniteGroup {N : ℕ} (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (i : Fin 2) (M k : ℕ) (t : ℝ) : Unitary H H :=
  exponentialGroup (idealColourFinitePrefix w S U i M k)
    (idealColourFinitePrefix_selfAdjoint w S U i M k) (-t/c.hbar)

theorem idealColourFiniteGroup_apply {N : ℕ} (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (i : Fin 2) (M k : ℕ) (t : ℝ) (v : H.E) :
    idealColourFiniteGroup w S U i M k t v =
      exp ((((-t/c.hbar : ℝ) : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) v := by
  change exp ((-t/c.hbar) • (Complex.I • idealColourFinitePrefix w S U i M k)) v = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  rfl

private theorem idealColourFinite_homogeneous {p : ℝ} (hp : 0 ≤ p) (A : Op H)
    (hA : IsSelfAdjoint A) (E : Spectrum H) {J : ℝ}
    (hComm : ∀ n : ℕ, ∀ u : H.E,
      let D := E.bounded (wickVertexDyadic_homogeneousCut p ((n : ℝ)+1))
      ‖D (A u) - A (D u)‖ ≤ J * ‖D u‖)
    (t : ℝ) {u y : H.E} (hy : Graph (E.mult (fun e => (|e|^p : ℝ))) u y) :
    ∃ z, Graph (E.mult (fun e => (|e|^p : ℝ))) (exponentialGroup A hA t u) z ∧
      ‖z‖ ≤ Real.exp (J * |t|) * ‖y‖ := by
  let f (e : ℝ) : ℂ := (|e|^p : ℝ)
  let g (n : ℕ) := wickVertexDyadic_homogeneousCut p ((n : ℝ)+1)
  have hg (n : ℕ) : IsBoundedBorel (g n) := by
    simpa only [g, max_eq_right (by positivity : (0 : ℝ) ≤ (n : ℝ)+1)] using
      wickVertexDyadic_homogeneousCut_borel hp ((n : ℝ)+1)
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_rpow_const hp).comp continuous_abs).measurable
  have hDom (v : H.E) (n : ℕ) : ∀ᵐ e ∂E.law v, ‖g n e‖ ≤ ‖f e‖ := by
    apply Eventually.of_forall
    intro e
    have he : 0 ≤ |e|^p := Real.rpow_nonneg (abs_nonneg _) _
    change ‖((min (|e|^p) ((n : ℝ)+1) : ℝ) : ℂ)‖ ≤ ‖((|e|^p : ℝ) : ℂ)‖
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_min he (by positivity)),
      Real.norm_of_nonneg he]
    exact min_le_left _ _
  have hLim (v : H.E) : ∀ᵐ e ∂E.law v, Tendsto (fun n => g n e) atTop (𝓝 (f e)) := by
    apply Eventually.of_forall
    intro e
    obtain ⟨m, hm⟩ := exists_nat_gt (|e|^p)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    simp only [g, wickVertexDyadic_homogeneousCut, f, min_eq_left (show |e|^p ≤ (n : ℝ)+1 by linarith)]
  apply wickVertexDyadic_graph_of_cutoffBound E hf g hg hDom hLim (exponentialGroup A hA t)
    (Real.exp_nonneg _) ?_ hy
  intro v n
  change ‖E.bounded (g n) (exp (t • (Complex.I • A)) v)‖ ≤ _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  exact wickVertexDyadic_boundedFlow_cutoffBound A hA (E.bounded (g n)) (hComm n) t v

/-- A single scaled graph constant works for all finite prefixes and all
energy compressions, uniformly in the positive dilation and signed time
through one. Only the prescribed window rows enter the commutator bound. -/
theorem idealColourFinite_scaledFlows_through {N : ℕ} (P : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (U : Fin 2 → ℕ → ℕ → Op H)
    (hU : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ i M k (m : ℕ), m ≤ q →
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (idealColourFiniteGroup w S U i M k) m C := by
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  obtain ⟨J, hJ, hComm⟩ := wickVertexDyadic_energyRelative_prefix P c R hρ hρ₀ hρ₁ hC₁ hC₂ q
  obtain ⟨B, hB, hPrice⟩ := splitting_stagePrice_bound (123+q)
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let C : ℝ := 2^q * (1+Real.exp (J*B/c.hbar))
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have h₁ : 1 ≤ w.J n := by linarith [(w.stage n).1]
    have h₂ := Real.log_nonneg (show 1 ≤ 1 + Real.log (w.J n) by linarith [Real.log_nonneg h₁])
    dsimp [ℓ, wickVertexDyadicStageLength]
    linarith
  have hStage (n : ℕ) : ℓ n^(123+q) * Real.sqrt ((w.cap n : ℝ)+1) / r n ≤ B := by
    have hr : 2 ≤ r n := by
      simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : 1 ≤ w.d+n)
    have hc := Nat.cast_le (α := ℝ).mpr (hcap n)
    push_cast at hc
    have hc' : (w.cap n : ℝ) ≤ 2 * r n ^ 2 * (w.J n)^(-1/8 : ℝ) := by
      refine hc.trans ?_
      have hArg : 0 ≤ ((2 : ℝ)^(w.d+n))^2 * (w.J n)^(-1/8 : ℝ) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [(w.stage n).1]) _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hArg) (by norm_num)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (wickVertexDyadic_capStageBound hr (w.stage n).1 (w.stage n).2 hc')
      (pow_nonneg (zero_le_one.trans (hℓ n)) _)).trans (hPrice _ (w.stage n).1)
  refine ⟨C, ?_, fun {L} hL i M k m hm => ?_⟩
  · dsimp only [C]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (Real.exp_nonneg _))
  have hBound := rareReturn_colour_scaledPowerFlow S c (idealColourFiniteGroup w S U i M k)
    hL (p := (m : ℝ)) (Nat.cast_nonneg m) (Real.exp_nonneg (J*B/c.hbar)) ?_
  · intro t ht u z hz
    obtain ⟨v, hv, hn⟩ := hBound t ht hz
    refine ⟨v, hv, hn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_natCast] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  · intro t ht u y hy
    let A := idealColourFinitePrefix w S U i M k
    have hCut (n : ℕ) (v : H.E) :=
      hComm S w.d ℓ (wickVertexDyadic_colourBlockPrefix w.d i M) w.I w.cap w.F
        (D := (2*w.C₁+1)*((k : ℝ)+1)) (by positivity [hC₁]) hB.le
        (fun n _ => hℓ n) (fun n _ => w.meets n) w.bounded (fun n _ => hStage n)
        (U i k) (hU i k) (Nat.cast_nonneg m) (by exact_mod_cast hm) (by positivity : 0 < (n : ℝ)+1) v
    obtain ⟨z, hz, hn⟩ := idealColourFinite_homogeneous (Nat.cast_nonneg m) A
      (idealColourFinitePrefix_selfAdjoint w S U i M k) (S.fock c.hbar).energy
      (fun n v => hCut n v) (-t/c.hbar) hy
    refine ⟨z, hz, hn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))⟩
    rw [abs_div, abs_neg, abs_of_pos c.quantum, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hJ hB.le) (abs_le.mpr ht)) c.quantum.le

/-- The order-three specialization used by the finite Duhamel comparison. -/
theorem idealColourFinite_scaledFlows {N : ℕ} (P : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (U : Fin 2 → ℕ → ℕ → Op H)
    (hU : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ i M k (m : ℕ), m ≤ 3 →
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (idealColourFiniteGroup w S U i M k) m C :=
  idealColourFinite_scaledFlows_through P R hρ hρ₀ hρ₁ w hd hcap S U hU 3

end QG.Scalar.Dynamics.Radiation
