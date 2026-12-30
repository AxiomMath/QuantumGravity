import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourUncutWindow
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTailEnergy

/-! Removal of the energy compression on a fixed finite prefix. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {N : ℕ} {H : Hilbert}

private theorem idealColourUncut_limit_of_cauchy_bound
    (E : Spectrum H) (A : ℕ → Op H) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0))
    (hA : ∀ k l : ℕ, k ≤ l → ∀ {v z : H.E}, Graph (E.power 253) v z →
      ‖A l v - A k v‖ ≤ b k * ‖z‖) :
    ∃ T : (E.power 253).domain →ₗ[ℂ] H.E,
      (∀ v : (E.power 253).domain, Tendsto (fun k => A k (v : H.E)) atTop (𝓝 (T v))) ∧
      ∀ k (v : (E.power 253).domain) {z : H.E}, Graph (E.power 253) (v : H.E) z →
        ‖A k (v : H.E) - T v‖ ≤ b k * ‖z‖ := by
  have hCauchy (v : (E.power 253).domain) : CauchySeq (fun k => A k (v : H.E)) := by
    obtain ⟨z, hz⟩ := graphExists.mp v.property
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((by
      simpa only [zero_mul] using hb.mul_const ‖z‖ :
        Tendsto (fun k => b k * ‖z‖) atTop (𝓝 0)).eventually_lt_const hε)
    refine ⟨K, fun k hk l hl => ?_⟩
    rcases le_total k l with h | h
    · rw [dist_comm, dist_eq_norm]
      exact (hA k l h hz).trans_lt (hK k hk)
    · rw [dist_eq_norm]
      exact (hA l k h hz).trans_lt (hK l hl)
  choose T hT using fun v => cauchySeq_tendsto_of_complete (hCauchy v)
  let B : (E.power 253).domain →ₗ[ℂ] H.E :=
    { toFun := T
      map_add' := fun v w => tendsto_nhds_unique (hT (v+w))
        (((hT v).add (hT w)).congr fun k => ((A k).map_add (v : H.E) (w : H.E)).symm)
      map_smul' := fun a v => tendsto_nhds_unique (hT (a • v))
        (((hT v).const_smul a).congr fun k => ((A k).map_smul a (v : H.E)).symm) }
  refine ⟨B, hT, ?_⟩
  intro k v z hz
  rw [norm_sub_rev]
  apply le_of_tendsto (((hT v).sub tendsto_const_nhds).norm)
  exact eventually_atTop.mpr ⟨k, fun l hl => hA k l hl hz⟩

/-- The actual auxiliary prefix references converge on the shifted
laboratory energy graph of order 253. At fixed colour and shell prefix,
the rate is uniform in the vector and goes to zero with the compression
index. -/
theorem idealColourUncut_prefix_limit
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (i : Fin 2) (M : ℕ) :
    let E := (S.fock c.hbar).energy
    ∃ (T : (E.power 253).domain →ₗ[ℂ] H.E) (b : ℕ → ℝ),
      (∀ k, 0 ≤ b k) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ v : (E.power 253).domain,
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T v))) ∧
      ∀ k (v : (E.power 253).domain) {z : H.E}, Graph (E.power 253) (v : H.E) z →
        ‖idealColourCutReferencePrefix w S V i M k (v : H.E) - T v‖ ≤ b k * ‖z‖ := by
  let E := (S.fock c.hbar).energy
  let A := idealColourCutReferencePrefix w S V i M
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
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
  have hX : Tendsto x atTop atTop :=
    tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  have hStable (k l : ℕ) (hkl : k ≤ l) :
      (A l).comp (E.P (Iic (x k))) = (A k).comp (E.P (Iic (x k))) := by
    let Q := E.P (Iic (x k))
    let F := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip Q
    change F (∑ n ∈ J, idealColourCutShell w S n (V l n)) =
      F (∑ n ∈ J, idealColourCutShell w S n (V k n))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hEdge : x k+u/idealColourCutRadius w n ≤ d k := by
      dsimp only [x]
      linarith [div_le_self hu (idealColourCut_radius_one w n)]
    exact idealColourUncut_shell_restrict P R hρ hρ₀ hρ₁ w S n (hD hkl) (hd l)
      hEdge (V k n) (V l n) (hV k n) (hV l n)
  choose C hC hPrice using fun n => idealColourUncut_shell_price P R hρ hρ₀ hρ₁ w S n
  let C₀ := ∑ n ∈ J, C n
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun n _ => hC n
  have hBound (k : ℕ) (D : ℝ) (hD₀ : 0 ≤ D) :
      ‖(A k).comp (E.P (Iic D))‖ ≤ C₀*(1+D)^250 := by
    let Q := E.P (Iic D)
    let F := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip Q
    change ‖F (∑ n ∈ J, idealColourCutShell w S n (V k n))‖ ≤ _
    rw [map_sum]
    calc
      _ ≤ ∑ n ∈ J, ‖F (idealColourCutShell w S n (V k n))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ J, C n*(1+D)^2 :=
        Finset.sum_le_sum fun n _ => hPrice n (d k) D (hd k) hD₀ (V k n) (hV k n)
      _ = C₀*(1+D)^2 := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+D) (by decide : 2 ≤ 250)) hC₀
  let b (k : ℕ) := ((2:ℝ)^251*(2*C₀)) * (1+x k)⁻¹
  have hb (k : ℕ) : 0 ≤ b k := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 251) (by positivity))
      (inv_nonneg.mpr (by linarith [hx₀ k]))
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    have htop : Tendsto (fun k => 1+x k) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hX
    simpa only [b, Function.comp_def, mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp htop).const_mul ((2:ℝ)^251*(2*C₀))
  have hDiff (k l : ℕ) (hkl : k ≤ l) {v z : H.E} (hz : Graph (E.power 253) v z) :
      ‖A l v - A k v‖ ≤ b k * ‖z‖ := by
    let Δ := A l - A k
    have hCap (D : ℝ) (hD₀ : 0 ≤ D) :
        ‖Δ.comp (E.P (Iic D))‖ ≤ (2*C₀)*(1+D)^250 := by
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
      idealColourCut_energy_tail E Δ (by positivity : 0 ≤ 2*C₀) hCap (hx₀ k) 1 hGraph
  obtain ⟨T, hT, hRate⟩ := idealColourUncut_limit_of_cauchy_bound E A b hb₀ hDiff
  exact ⟨T, b, hb, hb₀, hT, hRate⟩

/-- At fixed prefix length one rate works for both colours. -/
theorem idealColourUncut_prefix_limit_colours
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (M : ℕ) :
    let E := (S.fock c.hbar).energy
    ∃ (T : Fin 2 → (E.power 253).domain →ₗ[ℂ] H.E) (b : ℕ → ℝ),
      (∀ k, 0 ≤ b k) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ i (v : (E.power 253).domain),
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T i v))) ∧
      ∀ i k (v : (E.power 253).domain) {z : H.E}, Graph (E.power 253) (v : H.E) z →
        ‖idealColourCutReferencePrefix w S V i M k (v : H.E) - T i v‖ ≤ b k * ‖z‖ := by
  choose T b hb hlim hT hRate using fun i => idealColourUncut_prefix_limit P R hρ hρ₀ hρ₁ w S V hV i M
  let B (k : ℕ) := ∑ i : Fin 2, b i k
  refine ⟨T, B, fun k => Finset.sum_nonneg (fun i _ => hb i k), ?_, hT, ?_⟩
  · have h : Tendsto B atTop (𝓝 (∑ _i : Fin 2, (0:ℝ))) :=
      tendsto_finsetSum _ (fun i _ => hlim i)
    simpa only [Finset.sum_const_zero] using h
  · intro i k v z hz
    exact (hRate i k v hz).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => b j k) (fun j _ => hb j k) (Finset.mem_univ i))
      (norm_nonneg _))

end QG.Scalar.Dynamics.Radiation
