import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyColour
import Mathlib.Analysis.ODE.Gronwall

/-! The applied commutator along the signed colour flow. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private exponentialAction exponentialAction_add exponentialAction_zero
  exponentialAction_norm from QG.Scalar.Fields.Operators.PlateauFit

local instance appliedGraphNormedAlgebraRat {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- A bounded relative commutator controls the signed exponential's
applied commutator with the exact exponential increment. -/
theorem wickVertexDyadic_boundedFlow_appliedCutoff {H : Hilbert}
    (A : Op H) (hA : IsSelfAdjoint A) (D : Op H) {K : ℝ} (hK : 0 ≤ K)
    (hComm : ∀ u : H.E, ‖D (A u) - A (D u)‖ ≤ K * ‖D u‖)
    (t : ℝ) (u : H.E) :
    let U := exp (((t : ℂ) * Complex.I) • A)
    ‖D (U u) - U (D u)‖ ≤ (Real.exp (K*|t|)-1) * ‖D u‖ := by
  intro U
  let B : Op H := t • (Complex.I • A)
  let P (s : ℝ) := exp (s • B)
  let Q (s : ℝ) := exp (s • (-B))
  let f (s : ℝ) := (Q s * D * P s) u - D u
  let f' (s : ℝ) := (Q s * (D*B - B*D) * P s) u
  let k := K*|t|
  have hP (s : ℝ) : P s = exponentialAction A (s*t) := by
    unfold P B exponentialAction
    rw [smul_smul]
  have hQ (s : ℝ) : Q s = exponentialAction A (-(s*t)) := by
    unfold Q B exponentialAction
    rw [smul_neg, smul_smul, neg_smul]
  have hd (s : ℝ) : HasDerivAt f (f' s) s := by
    have h₁ := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-B) s).mul_const D
    have h₂ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
    have h₃ := h₁.mul h₂
    have he : ((Q s * (-B)) * D) * P s + Q s * D * (B * P s) =
        Q s * (D*B - B*D) * P s := by noncomm_ring
    rw [show exp (s • (-B)) = Q s from rfl, show exp (s • B) = P s from rfl, he] at h₃
    have hEval := ((ContinuousLinearMap.apply ℂ H.E u).restrictScalars ℝ).hasFDerivAt (x := Q s * D * P s)
    have hv := (hEval.comp_hasDerivAt s h₃).sub_const (D u)
    exact hv
  have hQnorm (s : ℝ) (v : H.E) : ‖Q s v‖ = ‖v‖ :=
    hQ s ▸ exponentialAction_norm A hA (-(s*t)) v
  have hQinv (s : ℝ) (v : H.E) : Q s (P s v) = v := by
    rw [hQ, hP, exponentialAction_add, neg_add_cancel, exponentialAction_zero]
  have hfb (s : ℝ) : ‖f' s‖ ≤ k * ‖f s‖ + k * ‖D u‖ := by
    have hRel (v : H.E) : (D*B - B*D) v =
        (((t : ℂ)*Complex.I) : ℂ) • (D (A v) - A (D v)) := by
      change D (B v) - B (D v) = _
      have hB : B = ((t : ℂ)*Complex.I) • A := by
        change t • (Complex.I • A) = _
        rw [← Complex.real_smul, smul_assoc]
      rw [hB, smul_apply, smul_apply, map_smul, smul_sub]
    change ‖Q s ((D*B - B*D) (P s u))‖ ≤ _
    rw [hQnorm, hRel, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    have hErr : ‖D (P s u)‖ ≤ ‖f s‖ + ‖D u‖ := by
      rw [← hQnorm s (D (P s u))]
      simpa only [f, mul_apply_eq_comp, add_comm ‖D u‖] using norm_le_insert' (Q s (D (P s u))) (D u)
    calc
      _ ≤ |t| * (K * ‖D (P s u)‖) := mul_le_mul_of_nonneg_left (hComm _) (abs_nonneg _)
      _ = k * ‖D (P s u)‖ := by dsimp [k]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hErr (mul_nonneg hK (abs_nonneg _))).trans_eq (mul_add ..)
  have hf₀ : f 0 = 0 := by
    change (exp ((0 : ℝ) • (-B)) * D * exp ((0 : ℝ) • B)) u - D u = 0
    simp
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := (0 : ℝ)) (b := 1) (K := k) (δ := 0) (ε := k * ‖D u‖)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    (by rw [hf₀, norm_zero]) (fun s _ => hfb s) 1 (by norm_num)
  have hBound : ‖f 1‖ ≤ (Real.exp k-1) * ‖D u‖ := by
    by_cases hk : k = 0
    · simpa only [hk, gronwallBound_K0, Real.exp_zero, sub_self, zero_mul, add_zero] using h
    · simp only [gronwallBound_of_K_ne_0 hk, sub_zero, mul_one, zero_mul, zero_add,
        mul_div_cancel_left₀ _ hk, mul_comm ‖D u‖] at h
      exact h
  have hPU : P 1 = U := by
    unfold P B U
    rw [one_smul, ← Complex.real_smul, smul_assoc]
  rw [← hPU, ← hQnorm 1, map_sub, hQinv]
  exact hBound

/-- The applied cutoff estimate survives first the energy windows and
then the physical colour prefixes, with the same signed-time price. -/
theorem wickVertexDyadic_colourFlow_appliedCutoff {H : Hilbert} (A : ℕ → ℕ → Op H)
    (hA : ∀ M j, IsSelfAdjoint (A M j)) (D : Op H) {K : ℝ} (hK : 0 ≤ K)
    (hComm : ∀ M j (u : H.E), ‖D (A M j u) - A M j (D u)‖ ≤ K * ‖D u‖)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (scale : ℝ)
    (hW : ∀ M (t : ℝ) (u : H.E), Tendsto
      (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u)))
    (hV : ∀ t (u : H.E), Tendsto (fun M => W M (scale*t) u) atTop (𝓝 (V t u)))
    (t : ℝ) (u : H.E) :
    ‖D (V t u) - V t (D u)‖ ≤ (Real.exp ((K*|scale|)*|t|)-1) * ‖D u‖ := by
  rw [mul_assoc, ← abs_mul]
  apply le_of_tendsto ((((D.continuous.tendsto _).comp (hV t u)).sub (hV t (D u))).norm)
  filter_upwards [] with M
  apply le_of_tendsto ((((D.continuous.tendsto _).comp (hW M (scale*t) u)).sub
    (hW M (scale*t) (D u))).norm)
  exact Eventually.of_forall fun j => wickVertexDyadic_boundedFlow_appliedCutoff (A M j)
    (hA M j) D hK (hComm M j) (scale*t) u

/-- Removing the capped energy multiplier gives the applied estimate on
the actual energy operator and produces its output graph. -/
theorem wickVertexDyadic_energyGraph_applied_of_cutoffs {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (V : Unitary H H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ∀ u : H.E,
      let D := E.bounded (wickVertexDyadic_homogeneousCut 1 ((n : ℝ)+1))
      ‖D (V u) - V (D u)‖ ≤ M * ‖D u‖)
    {u w : H.E} (hu : Graph E.operator u w) :
    ∃ z, Graph E.operator (V u) z ∧ ‖z - V w‖ ≤ M * ‖w‖ := by
  let g (n : ℕ) := wickVertexDyadic_homogeneousCut 1 ((n : ℝ)+1)
  have hg (n : ℕ) : IsBoundedBorel (g n) := by
    simpa only [g, max_eq_right (by positivity : (0 : ℝ) ≤ (n : ℝ)+1)] using
      wickVertexDyadic_homogeneousCut_borel (zero_le_one : (0 : ℝ) ≤ 1) ((n : ℝ)+1)
  have hDom (v : H.E) (n : ℕ) : ∀ᵐ x ∂E.law v, ‖g n x‖ ≤ ‖freq x‖ := by
    filter_upwards [positiveAE hE v] with x hx
    have hMin : 0 ≤ min x ((n : ℝ)+1) := le_min hx (by positivity)
    simp only [g, wickVertexDyadic_homogeneousCut, Real.rpow_one, abs_of_nonneg hx, freq,
      Complex.norm_real, Real.norm_of_nonneg hx, Real.norm_of_nonneg hMin, min_le_left]
  have hLim (v : H.E) : ∀ᵐ x ∂E.law v, Tendsto (fun n => g n x) atTop (𝓝 (freq x)) := by
    filter_upwards [positiveAE hE v] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    simp only [g, wickVertexDyadic_homogeneousCut, Real.rpow_one, abs_of_nonneg hx, freq,
      min_eq_left (show x ≤ (m : ℝ)+1 by linarith)]
  have hBound (v : H.E) (n : ℕ) : ‖E.bounded (g n) (V v)‖ ≤ (M+1) * ‖E.bounded (g n) v‖ := by
    have h₁ := norm_le_insert' (E.bounded (g n) (V v)) (V (E.bounded (g n) v))
    rw [V.norm_map] at h₁
    exact h₁.trans ((add_le_add (le_refl _) (h n v)).trans_eq (by ring))
  obtain ⟨z, hz, _⟩ := wickVertexDyadic_graph_of_cutoffBound E freqMeas g hg hDom hLim V
    (by linarith : 0 ≤ M+1) hBound hu
  have hConv (v a : H.E) (ha : Graph E.operator v a) :
      Tendsto (fun n => E.bounded (g n) v) atTop (𝓝 a) :=
    (graphByCuts freqMeas hg (Eventually.of_forall (hDom v)) (hLim v)).mp ha
  have hu' := hConv u w hu
  have hz' := hConv (V u) z hz
  exact ⟨z, hz, le_of_tendsto_of_tendsto
    ((hz'.sub (V.continuous.tendsto _ |>.comp hu')).norm) (hu'.norm.const_mul M)
    (Eventually.of_forall fun n => h n u)⟩

/-- The literal physical colour satisfies the applied first-energy
bound on the exact energy domain for every signed time. -/
theorem wickVertexDyadic_physicalColour_appliedEnergy {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ)
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (D : ℕ → ℝ) (_hD : ∀ j, 0 ≤ D j) (i : Fin 2) {B : ℝ}, 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n, 1 ≤ ℓ n) →
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n, ℓ n^124 * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → ℕ → Op H),
    (∀ j n u v, ⟪u, U j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
      wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
    ∀ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H),
    (∀ M (t : ℝ) (u : H.E), Tendsto
      (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
    (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
    ∀ (t : ℝ) {u w : H.E},
      let E := (S.fock c.hbar).energy
      Graph E.operator u w →
      ∃ z, Graph E.operator (V t u) z ∧ ‖z-V t w‖ ≤ (Real.exp ((K*B)*|t|)-1) * ‖w‖ := by
  obtain ⟨K, hK, hPre⟩ := wickVertexDyadic_energyRelative_prefix C c R hρ hρ₀ hρ₁ hC₁ hC₂ 1
  refine ⟨K*c.hbar⁻¹, by positivity [c.quantum], ?_⟩
  intro H S d ℓ I cap F D hD i B hB r hℓ hI hF hPrice U hU A W V hW hV t u w E hu
  have hSelf (M j : ℕ) : IsSelfAdjoint (A M j) := by
    unfold A
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (C₁/r n) (C₂/(r n)^2) _ ?_
    change star (U j n + star (U j n)) = U j n + star (U j n)
    rw [star_add, star_star, add_comm]
  have hTime (s : ℝ) : (-c.hbar⁻¹)*s = -s/c.hbar := by rw [div_eq_mul_inv]; ring
  have hV' (s : ℝ) (v : H.E) : Tendsto (fun M => W M ((-c.hbar⁻¹)*s) v) atTop (𝓝 (V s v)) := by
    rw [hTime]
    exact (hV v).tendsto_at s
  have hE : E.nonnegative := (freeOrbit (S.fock c.hbar) c.quantum).positive
  apply wickVertexDyadic_energyGraph_applied_of_cutoffs E hE (V t)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity [c.quantum]))) ?_ hu
  intro n v
  let G := E.bounded (wickVertexDyadic_homogeneousCut 1 ((n : ℝ)+1))
  have hComm (M j : ℕ) (z : H.E) : ‖G (A M j z) - A M j (G z)‖ ≤ K*B*‖G z‖ :=
    hPre S d ℓ (wickVertexDyadic_colourBlockPrefix d i M) I cap F (hD j) hB
      (fun n _ => hℓ n) (fun n _ => hI n) hF (fun n _ => hPrice n) (U j) (hU j)
      (by norm_num) (by norm_num) (by positivity) z
  simpa only [G, abs_neg, abs_of_nonneg (inv_nonneg.mpr c.quantum.le), mul_right_comm K B c.hbar⁻¹]
    using wickVertexDyadic_colourFlow_appliedCutoff A hSelf G (mul_nonneg hK hB)
      hComm W V (-c.hbar⁻¹) hW hV' t v

end QG.Scalar.Fields
