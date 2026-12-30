import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftNorm

/-! Factorial convergence propagates the sharp first-insertion estimate
through the exact hard-shift exponential at every nonnegative graph order. -/

noncomputable section
open Filter MeasureTheory NormedSpace ContinuousLinearMap
open scoped Classical Topology

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Recognition

open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy
open private graph_smul_pair from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c}

private theorem rareReturn_graph_tsum {H : Hilbert} {A : PartialOp H} (hA : A.IsClosed)
    {f g : ℕ → H.E} (hf : Summable f) (hg : Summable g) (h : ∀ n, Graph A (f n) (g n)) :
    Graph A (∑' n, f n) (∑' n, g n) := by
  have hs (s : Finset ℕ) : (∑ i ∈ s, f i, ∑ i ∈ s, g i) ∈ A.graph := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (0 : H.E × H.E) ∈ A.graph
      exact A.graph.zero_mem
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact A.graph.add_mem (graphMem.mp (h i)) ih
  exact graphMem.mpr (hA.mem_of_tendsto (hf.hasSum.prodMk_nhds hg.hasSum) (Eventually.of_forall hs))

private theorem rareReturn_exp_tail (A : Op x.H) (u : x.H.E) :
    HasSum (fun n : ℕ => (((n+1).factorial : ℝ)⁻¹) • ((A^(n+1)) u))
      (exp A u - u) := by
  let a (n : ℕ) : Op x.H := ((n.factorial : ℝ)⁻¹) • A^n
  have ha : HasSum a (exp A) := by
    simpa only [expSeries_apply_eq, a] using expSeries_hasSum_exp (𝕂 := ℝ) A
  have h := ((hasSum_nat_add_iff 1).mpr (by
    simpa [a] using ha : HasSum a (exp A - 1 + ∑ i ∈ Finset.range 1, a i)))
  have h' := (ContinuousLinearMap.apply ℂ x.H.E u).hasSum h
  simpa only [a, ContinuousLinearMap.apply_apply, smul_apply, sub_apply, one_apply_eq_self] using h'

private theorem rareReturn_exp_homogeneous (A : Op x.H)
    (hA : ∀ {D : ℝ} {u : x.H.E}, boundedEnergy x D u → boundedEnergy x (2*D) (A u))
    {D q M : ℝ} (hD : 0 < D) (hq : 0 ≤ q) {u : x.H.E}
    (hu : boundedEnergy x D u) (hAu : ‖A u‖ ≤ M) :
    ‖exp A u - u‖ ≤ Real.exp ‖A‖ * M ∧
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (exp A u - u) z ∧
        ‖z‖ ≤ D^q * (2^q * Real.exp (2^q * ‖A‖) * M) := by
  let b (n : ℕ) := (A^(n+1)) u
  let k (n : ℕ) := (((n+1).factorial : ℝ)⁻¹)
  have hk (n : ℕ) : 0 ≤ k n := by unfold k; positivity
  have hk' (n : ℕ) : k n ≤ ((n.factorial : ℝ)⁻¹) := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hn (n : ℕ) : ‖b n‖ ≤ ‖A‖^n * M := by
    change ‖(A^(n+1)) u‖ ≤ _
    rw [pow_succ, mul_apply_eq_comp]
    by_cases hn : n = 0
    · simpa [hn] using hAu
    · exact ((A^n).le_opNorm (A u)).trans
        (mul_le_mul (norm_pow_le' A (Nat.pos_of_ne_zero hn)) hAu (norm_nonneg _) (by positivity))
  have hE (n : ℕ) : boundedEnergy x ((2 : ℝ)^(n+1) * D) (b n) := by
    induction n with
    | zero => simpa only [b, Nat.zero_add, pow_one] using hA hu
    | succ n ih =>
      have hh := hA ih
      rw [show (2 : ℝ)^(n+1+1)*D = 2*((2 : ℝ)^(n+1)*D) by rw [pow_succ]; ring]
      simpa only [b, pow_succ' A (n+1), mul_apply_eq_comp] using hh
  choose z hz hzn using fun n => hardShiftHomogeneousGraph_of_cut (by positivity) hq (hE n)
  have hf : HasSum (fun n => k n • b n) (exp A u - u) := rareReturn_exp_tail A u
  have H (r : ℝ) (hr : 0 ≤ r) : HasSum (fun n : ℕ => r^n * (n.factorial : ℝ)⁻¹) (Real.exp r) := by
    simpa only [div_eq_mul_inv, Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp r
  have hsum (v : ℕ → x.H.E) {F r : ℝ} (hr : 0 ≤ r)
      (hb : ∀ n, ‖v n‖ ≤ F * (r^n * (n.factorial : ℝ)⁻¹)) :
      Summable v ∧ ‖∑' n, v n‖ ≤ F * Real.exp r := by
    have h := (H r hr).mul_left F
    have hs := h.summable.of_nonneg_of_le (fun n => norm_nonneg (v n)) hb
    exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb h.summable).trans_eq h.tsum_eq)⟩
  have h₁ : ∀ n, ‖k n • b n‖ ≤ M * (‖A‖^n * (n.factorial : ℝ)⁻¹) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (hk n)]
    refine (mul_le_mul (hk' n) (hn n) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h₂ : ∀ n, ‖k n • z n‖ ≤ (D^q * 2^q * M) *
      ((2^q * ‖A‖)^n * (n.factorial : ℝ)⁻¹) := by
    intro n
    have hb : ‖z n‖ ≤ (((2 : ℝ)^(n+1))*D)^q * (‖A‖^n * M) :=
      (hzn n).trans (mul_le_mul_of_nonneg_left (hn n) (Real.rpow_nonneg (by positivity) _))
    rw [norm_smul, Real.norm_of_nonneg (hk n)]
    refine (mul_le_mul (hk' n) hb (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hD.le, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm ((n+1 : ℕ) : ℝ) q, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      pow_succ, mul_pow]
    ring
  obtain ⟨_,h₁'⟩ := hsum _ (norm_nonneg A) h₁
  obtain ⟨hs,h₂'⟩ := hsum _ (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^q) (norm_nonneg A)) h₂
  refine ⟨?_, ∑' n, k n • z n, ?_, ?_⟩
  · rw [← hf.tsum_eq, mul_comm]
    exact h₁'
  · rw [← hf.tsum_eq]
    apply rareReturn_graph_tsum (QG.Spectral.multClosed _ (radialFockEnergySymbol_measurable 0 q))
      hf.summable hs
    intro n
    exact_mod_cast graph_smul_pair (hz n) (k n : ℂ)
  · exact h₂'.trans_eq (by ring)

/-- Uniformly for both signed unit times and all times between them,
the exact hard-shift exponential has a sharp fixed-count increment
on the given lab energy sublevel. -/
theorem rareReturn_hardShift_flow_homogeneous {B q : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hq : 0 ≤ q) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D t : ℝ}, 0 < D → 2*D ≤ c.mass → |t| ≤ 1 →
      ∀ {u : x.H.E}, boundedEnergy x D u → finiteCount x N u →
      let d := (hardShiftGatedFlow hB hsmall).run t u - u
      ‖d‖ ≤ C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖ ∧
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) d z ∧
        ‖z‖ ≤ D^q * (C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖) := by
  obtain ⟨K,hK,hFirst⟩ := rareReturn_hardShift_gated_homogeneous c N
  let J := hardShiftGatedSkew (x := x) hB hsmall
  let L := (2 : ℝ)^q
  have hL : 1 ≤ L := Real.one_le_rpow (by norm_num) hq
  let C := (2*K) * L * Real.exp (L * ‖J‖)
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,?_⟩
  intro D t hD hDc ht u hu hN d
  let A := t • J
  let M := (2*K) * D * (1 + |Real.log (D/c.mass)|) * ‖u‖
  have hM : 0 ≤ M := by positivity
  have hNorm : ‖A‖ ≤ ‖J‖ := by
    change ‖t • J‖ ≤ ‖J‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hAction {E : ℝ} {v : x.H.E} (hv : boundedEnergy x E v) :
      boundedEnergy x (2*E) (A v) := by
    obtain ⟨hr,hl⟩ := rareReturn_hardShift_gated_boundedEnergy hB hsmall hv
    change x.F.energy.P (Set.Iic (2*E)) _ = _ at hr hl ⊢
    let R := hardShiftGatedRaising (x := x) hB hsmall
    change x.F.energy.P (Set.Iic (2*E)) (t • (R v - R.adjoint v)) =
      t • (R v - R.adjoint v)
    rw [map_smul_of_tower, map_sub, hr, hl]
  have hFirst' : ‖A u‖ ≤ M := by
    obtain ⟨⟨hr,hl⟩,_⟩ := hFirst hB hsmall hD hDc hq hu hN
    change ‖t • (hardShiftGatedRaising hB hsmall u -
      (hardShiftGatedRaising hB hsmall).adjoint u)‖ ≤ M
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ((norm_sub_le _ _).trans ?_)
    exact (add_le_add hr hl).trans_eq (by dsimp [M]; ring)
  obtain ⟨hn,z,hz,hzn⟩ := rareReturn_exp_homogeneous A hAction hD hq hu hFirst'
  have hh : Real.exp ‖A‖ ≤ L * Real.exp (L * ‖J‖) :=
    (Real.exp_le_exp.mpr (hNorm.trans (le_mul_of_one_le_left (norm_nonneg _) hL))).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hL)
  have hf : L * Real.exp (L * ‖A‖) ≤ L * Real.exp (L * ‖J‖) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hNorm (by positivity)))
      (by positivity)
  have hPrice : L * Real.exp (L * ‖J‖) * M =
      C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖ := by dsimp [C,M]; ring
  have hd : d = exp A u - u := by dsimp [d,A,J]; rw [hardShiftGatedFlow_apply]
  rw [hd]
  refine ⟨hn.trans ((mul_le_mul_of_nonneg_right hh hM).trans_eq hPrice), z, hz, hzn.trans ?_⟩
  rw [← hPrice]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hM) (Real.rpow_nonneg hD.le _)

end QG.Scalar.Fields
