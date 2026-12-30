import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic

/-! Signed quadratic Taylor control at fixed integer energy order. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private smooth_const_of_powers smooth_fixed_free from QG.Scalar.Fields.Returns.Closing.RareReturnWickControl
open private closing_nonlinear_vac_graph from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic

/-- With actual normal-form realizations for the two Wick factors the
freely transported product has a strong second derivative continuous in
the fixed integer energy graph. Its norm uses the realization bounds
at the requested order and the next two orders. -/
private theorem closing_quadratic_product_power_graph {H : Hilbert} {h : ℝ}
    (S : Sectors H) (B : WhiteBasis) (P Q : WickForm) (K₁ K₂ : ℕ → ℝ)
    (hh : 0 < h) (t : ℝ) (m : ℕ)
    (hP : WickForm.GraphControl P S B (S.fock h).energy K₁)
    (hQ : WickForm.GraphControl Q S B (S.fock h).energy K₂) :
    let E := (S.fock h).energy
    let w := fun b => Q.action S B b ((S.fock h).free t (P.action S B b S.vac))
    ∃ v₁ v₂ y : ℝ → H.E,
      (∀ b, HasDerivAt w (v₁ b) b) ∧ (∀ b, HasDerivAt v₁ (v₂ b) b) ∧
      Continuous v₂ ∧ Continuous y ∧ (∀ b, Graph (E.power m) (v₂ b) (y b)) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ j ≤ m+2, K₁ j ≤ M) → (∀ j ≤ m+2, K₂ j ≤ M) →
        ∀ b, ‖y b‖ ≤ 4 * M^2 * Real.exp (2 * M * |b|) * ‖S.vac‖ := by
  let F := S.fock h
  let E := F.energy
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  have hVac : SmoothFamily E (fun _ : ℝ => S.vac) := (S.energyScale hh).vacuum
  obtain ⟨y, hyS, hy⟩ := hP.smooth_insert hE hVac
  obtain ⟨z, hzS, hz⟩ := hP.smooth_insert hE hyS
  have hyC : SmoothFamily E (fun _ : ℝ => y 0) :=
    smooth_const_of_powers (fun m => hyS.mem_power hE m 0)
  have hzC : SmoothFamily E (fun _ : ℝ => z 0) :=
    smooth_const_of_powers (fun m => hzS.mem_power hE m 0)
  have h₀ := smooth_fixed_free F t (hP.smooth_action hE continuous_id hVac)
  have h₁ := smooth_fixed_free F t (hP.smooth_action hE continuous_id hyC)
  have h₂ := smooth_fixed_free F t (hP.smooth_action hE continuous_id hzC)
  obtain ⟨a, haS, ha⟩ := hQ.smooth_insert hE h₀
  obtain ⟨a₁, h₁S, ha₁⟩ := hQ.smooth_insert hE h₁
  obtain ⟨a₂, h₂S, ha₂⟩ := hQ.smooth_insert hE haS
  let V := (freeOrbit F hh).V (-t, 0)
  have hV (v : H.E) : V v = F.free t v := translations_time F t v
  have hProd := rareReturn_transported_product_second (P.stone_action S B) (Q.stone_action S B)
    (Q.continuous_action S B) V (hy 0) (hz 0)
    (fun b => by simpa only [hV, id_eq] using ha b)
    (fun b => by simpa only [hV, id_eq] using ha₁ b) ha₂
    h₁S.continuous
  simp only [hV] at hProd
  obtain ⟨d₁, d₂⟩ := hProd
  have hS := (hQ.smooth_action hE continuous_id ((h₂S.add (h₁S.const_smul 2)).add h₂)).const_smul (-1)
  obtain ⟨g, hg, hgraph⟩ := hS m
  refine ⟨_, _, g, d₁, d₂, ?_, hg, ?_, ?_⟩
  · simpa only [neg_one_smul, id_eq] using hS.continuous
  · simpa only [neg_one_smul, id_eq] using hgraph
  intro M hM hK₁ hK₂ b
  let R := Real.exp (M * |b|)
  have hR : 0 ≤ R := Real.exp_nonneg _
  have insert {X : WickForm} {K : ℕ → ℝ} (hX : X.GraphControl S B E K)
      {m : ℕ} {v w : H.E} {N : ℝ} (hK : K m ≤ M)
      (hv : E.graphBound ((m + 1 : ℕ) : ℝ) v N)
      (hw : Graph (X.stoneSpectrum S B).operator v w) : E.graphBound m w (M * N) := by
    obtain ⟨v', hv', hn⟩ := hv
    obtain ⟨w', hw', hb⟩ := hX.insert_bound hE m hv' hw
    exact ⟨w', hw', hb.trans (mul_le_mul hK hn (norm_nonneg _) hM)⟩
  have flow {X : WickForm} {K : ℕ → ℝ} (hX : X.GraphControl S B E K)
      {m : ℕ} {v : H.E} {N : ℝ} (hK : K m ≤ M) (hv : E.graphBound m v N) :
      E.graphBound m (X.action S B b v) (R * N) := by
    obtain ⟨v', hv', hn⟩ := hv
    obtain ⟨w, hw, hb⟩ := hX.action_bound hE m b hv'
    exact ⟨w, hw, hb.trans (mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))) hn (norm_nonneg _) hR)⟩
  have free {m : ℕ} {v : H.E} {N : ℝ} (hv : E.graphBound m v N) :
      E.graphBound m (F.free t v) N := by
    obtain ⟨v', hv', hn⟩ := hv
    refine ⟨F.free t v', boundedPreserves (powerMeas m) (forwardBB h t) hv', ?_⟩
    rw [← hV, V.norm_map]
    exact hn
  have vac : E.graphBound ((m+2 : ℕ) : ℝ) S.vac ‖S.vac‖ :=
    ⟨S.vac, closing_nonlinear_vac_graph S h _, le_rfl⟩
  have hyB := insert hP (hK₁ (m+1) (by omega)) vac (hy 0)
  have hzB := insert hP (hK₁ m (by omega)) hyB (hz 0)
  have haB := insert hQ (hK₂ (m+1) (by omega)) (free (flow hP (hK₁ (m+2) le_rfl) vac)) (ha b)
  have ha₁B := insert hQ (hK₂ m (by omega)) (free (flow hP (hK₁ (m+1) (by omega)) hyB)) (ha₁ b)
  have ha₂B := insert hQ (hK₂ m (by omega)) haB (ha₂ b)
  have hzFree := free (flow hP (hK₁ m (by omega)) hzB)
  obtain ⟨u, hu, huB⟩ := ha₂B
  obtain ⟨v, hv, hvB⟩ := ha₁B
  obtain ⟨w, hw, hwB⟩ := hzFree
  have h2v := (E.power m).graph.smul_mem (2 : ℂ) (graphMem.mp hv)
  have hSum : E.graphBound m
      (a₂ b + (2 : ℂ) • a₁ b + F.free t (P.action S B b (z 0)))
      (4 * M^2 * R * ‖S.vac‖) := by
    refine ⟨u + (2 : ℂ) • v + w, graphMem.mpr
      ((E.power m).graph.add_mem
        ((E.power m).graph.add_mem (graphMem.mp hu) h2v) (graphMem.mp hw)), ?_⟩
    calc
      _ ≤ ‖u‖ + ‖(2 : ℂ) • v‖ + ‖w‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = ‖u‖ + 2 * ‖v‖ + ‖w‖ := by rw [norm_smul, Complex.norm_ofNat]
      _ ≤ _ := (add_le_add (add_le_add huB (mul_le_mul_of_nonneg_left hvB (by norm_num))) hwB).trans_eq
        (by ring)
  obtain ⟨j, hj, hjB⟩ := flow hQ (hK₂ m (by omega)) hSum
  have hneg := graphMem.mpr ((E.power m).graph.smul_mem (-1 : ℂ) (graphMem.mp hj))
  have hgEq : g b = (-1 : ℂ) • j := graphUnique (hgraph b) hneg
  rw [hgEq]
  rw [neg_one_smul, norm_neg]
  refine hjB.trans_eq ?_
  have hExp : Real.exp (2 * M * |b|) = R * R := by
    rw [show 2 * M * |b| = M * |b| + M * |b| by ring, Real.exp_add]
  rw [hExp]
  ring

/-- Taylor's formula in a fixed integer energy graph for either sign of strength. -/
theorem rareReturn_closing_quadratic_product_power_taylor {H : Hilbert} {h : ℝ}
    (S : Sectors H) (B : WhiteBasis) (P Q : WickForm) (K₁ K₂ : ℕ → ℝ)
    (hh : 0 < h) (t : ℝ) (m : ℕ)
    (hP : WickForm.GraphControl P S B (S.fock h).energy K₁)
    (hQ : WickForm.GraphControl Q S B (S.fock h).energy K₂)
    (M : ℝ) (hM : 0 ≤ M) (hK₁ : ∀ j ≤ m+2, K₁ j ≤ M) (hK₂ : ∀ j ≤ m+2, K₂ j ≤ M) :
    let E := (S.fock h).energy
    let w := fun b => Q.action S B b ((S.fock h).free t (P.action S B b S.vac))
    ∃ d, HasDerivAt w d 0 ∧ ∀ b, E.graphBound m (w b - (w 0 + (b : ℂ) • d))
      (2 * M^2 * Real.exp (2 * M * |b|) * ‖S.vac‖ * b^2) := by
  obtain ⟨v₁, v₂, g, h₁, h₂, hV, hG, hg, hB⟩ :=
    closing_quadratic_product_power_graph S B P Q K₁ K₂ hh t m hP hQ
  refine ⟨v₁ 0, h₁ 0, fun b => ?_⟩
  have hb (r : ℝ) (hr : r ∈ Set.uIcc 0 b) : |r| ≤ |b| := by
    rcases le_total 0 b with hpos | hneg
    · rw [Set.uIcc_of_le hpos] at hr
      simpa only [abs_of_nonneg hr.1, abs_of_nonneg hpos] using hr.2
    · rw [Set.uIcc_of_ge hneg] at hr
      simpa only [abs_of_nonpos hr.2, abs_of_nonpos hneg] using neg_le_neg hr.1
  obtain ⟨y, hy, hyn⟩ := rareReturn_graph_taylor_signed (b := b)
    (M := 4 * M^2 * Real.exp (2 * M * |b|) * ‖S.vac‖)
    (powerClosed (S.fock h).energy m)
    (fun r _ => (h₁ r).hasDerivWithinAt) (fun r _ => (h₂ r).hasDerivWithinAt)
    hV.continuousOn hG.continuousOn (fun r hr => ⟨hg r, (hB M hM hK₁ hK₂ r).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb r hr) (by positivity)))
        (by positivity)) (norm_nonneg _))⟩)
  exact ⟨y, hy, hyn.trans_eq (by ring)⟩

end QG.Scalar.Fields
