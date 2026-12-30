import QG.Scalar.Fields.Returns.Closing.RareReturnWickComovingProduct
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubic
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

/-! The signed Taylor estimate of the complete centered free-wait shear word. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem quadratic_product_graph_two {H : Hilbert} {h : ℝ} (S : Sectors H)
    (hh : 0 < h) (B : WhiteBasis) (P Q : WickForm) (K₁ K₂ : ℕ → ℝ)
    (hP : P.GraphControl S B (S.fock h).energy K₁)
    (hQ : Q.GraphControl S B (S.fock h).energy K₂)
    {D : ℝ} (hD₁ : K₁ 2 ≤ D) (hD₂ : K₂ 2 ≤ D) (T b : ℝ) :
    (S.fock h).energy.graphBound (2 : ℕ)
      (Q.action S B b ((S.fock h).free T (P.action S B b S.vac))) (Real.exp (2 * D * |b|)) := by
  let F := S.fock h
  have hE := (S.energyScale hh).nonnegative
  have hVac : Graph (F.energy.power (↑(2 : ℕ) : ℝ)) S.vac S.vac := by
    change Graph (F.energy.power (↑(2 : ℕ) : ℝ)) F.o F.o
    rw [charge_power]
    refine (graphCongr _ ((powerMeas (↑(2 : ℕ))).comp measurable_fst) bbOne.1 ?_).mpr
      (graphOne _ _)
    filter_upwards [vacuum_charge_ae F] with p hp
    simp [hp, powerSymbol]
  obtain ⟨a, ha, hna⟩ := hP.action_bound hE 2 b hVac
  have hFree := boundedPreserves (powerMeas (↑(2 : ℕ))) (forwardBB h T) ha
  obtain ⟨z, hz, hn⟩ := hQ.action_bound hE 2 b hFree
  have hFNorm : ‖F.free T a‖ = ‖a‖ := by rw [← translations_time F T a]; exact (translations F.charge h (-T, 0)).norm_map a
  refine ⟨z, hz, ?_⟩
  rw [S.vac_norm, mul_one] at hna
  change ‖z‖ ≤ Real.exp (K₂ 2 * |b|) * ‖F.free T a‖ at hn
  rw [hFNorm] at hn
  calc
    _ ≤ Real.exp (K₂ 2 * |b|) * ‖a‖ := hn
    _ ≤ Real.exp (D * |b|) * Real.exp (D * |b|) := by
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD₂ (abs_nonneg _)))
        (hna.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD₁ (abs_nonneg _))))
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, show D * |b| + D * |b| = 2 * D * |b| by ring]

set_option maxHeartbeats 1500000 in
/-- On the ordinary comoving carrier, remove the exact scalar and quadratic
drift of the freely transported word. The centered output has the same
linear column as the pure quadratic product, to the displayed signed
Taylor and cubic value accuracy in the maximal half-order energy graph. -/
theorem rareReturn_centered_free_word_taylor {KSpace : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors KSpace) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∃ K₀ > (0 : ℝ),
      ∀ {L : ℝ} (_hL : 0 < L) (B : WhiteBasis) (g : Amp), Amplitude g →
        ∀ T N : ℝ, 0 ≤ N →
        let t := L*T
        let q := freeFlight t g
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
        ‖shift g‖ ≤ L*N → ‖shift q‖ ≤ L*N →
        let H := rareReturn_annularLog δ L
        let r := δ/(2*H)
        let R := 2*(1+M)*H
        let τ := -1 / c.hbar
        let P := A.form (shift g)
        let Q := A.form (shift q)
        let X := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
        let F := S.fock c.hbar
        let v (b : ℝ) := (S.scaling L).symm
          (Q.quadraticPart.action S B ((-τ)*b) (F.free t (P.quadraticPart.action S B (τ*b) S.vac)))
        let D := ∑ m ∈ Finset.range 4, C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
          Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / Real.sqrt (r^3) * (|τ| * N)
        let K : ℝ := K₀ * ((1+R)^2 * (1+r^(-3/4 : ℝ))) * H^8 * |τ|^2 * N^3
        ∃ v₁, HasDerivAt v v₁ 0 ∧ ∀ b : ℝ, ∃ phase : ℂ, ‖phase‖ = 1 ∧
          let y := A.W S B (-((b : ℂ) • q)) (F.free t (A.W S B ((b : ℂ) • g) S.vac))
          let s := L*b^2
          F.energy.graphBound (1/2)
            ((S.scaling L).symm ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm (phase⁻¹ • y)) -
              (v 0 + (b : ℂ) • v₁))
            (2 * D^2 * Real.exp (2 * D * |b|) * b^2 +
              (|b| * s * K) * Real.exp (|b| * s * K) * Real.exp (2 * D * |b|)) := by
  obtain ⟨C, hC, hW⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  obtain ⟨K, hK, hCubic⟩ := rareReturn_closing_cubic_graph A S hδ hM
  refine ⟨C, hC, K 1, hK 1, ?_⟩
  intro L hL B g hg T N hN t q hgs hqs hNg hNq H r R τ P Q X F v D K₀
  have hq : Amplitude q := freeFlight_valid t hg
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let U := dilationFrame hL
  let P' := (A.form (shift ((τ : ℂ) • g))).quadraticPart.pullback U
  let Q' := (A.form (shift (((-τ : ℝ) : ℂ) • q))).quadraticPart.pullback U
  let w (b : ℝ) := Q'.action S B b (F.free T (P'.action S B b S.vac))
  let cost (m : ℕ) := C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / Real.sqrt (r^3)
  let Cg (m : ℕ) := cost m / L * ‖shift ((τ : ℂ) • g)‖
  let Cq (m : ℕ) := cost m / L * ‖shift (((-τ : ℝ) : ℂ) • q)‖
  have hs {f : Amp} (hf : Amplitude f) (a : ℝ)
      (h : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift f) k = 0) :
      ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift ((a : ℂ) • f)) k = 0 := by
    rw [shift_smul a hf]
    filter_upwards [frameRep_real_smul a (shift f), h] with k hk hz hb
    simpa only [Pi.smul_apply, hz hb, smul_zero] using hk
  have hP : P'.GraphControl S B F.energy Cg := by
    convert hW hL (shift ((τ : ℂ) • g)) B (hs hg τ hgs) using 2
    dsimp only [Cg, cost, R, r, H]
    ring
  have hQ : Q'.GraphControl S B F.energy Cq := by
    convert hW hL (shift (((-τ : ℝ) : ℂ) • q)) B (hs hq (-τ) hqs) using 2
    dsimp only [Cq, cost, R, r, H]
    ring
  have hCost (m : ℕ) : 0 ≤ cost m := by dsimp only [cost]; positivity [hC m]
  have hTerm (m : ℕ) : 0 ≤ cost m * (|τ| * N) := by positivity [hCost m]
  have hD : 0 ≤ D := Finset.sum_nonneg fun m _ => hTerm m
  have hBound (m : ℕ) (hm : m ≤ 3) {a : ℝ} (ha : a ≤ L * (|τ| * N)) :
      cost m / L * a ≤ D := by
    calc
      _ ≤ cost m / L * (L * (|τ| * N)) :=
        mul_le_mul_of_nonneg_left ha (div_nonneg (hCost m) hL.le)
      _ = cost m * (|τ| * N) := by field_simp
      _ ≤ D := Finset.single_le_sum (f := fun j => cost j * (|τ| * N))
        (fun j _ => hTerm j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hg' : ‖shift ((τ : ℂ) • g)‖ ≤ L * (|τ| * N) := by
    rw [shift_smul τ hg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hNg (abs_nonneg _)).trans_eq (by ring)
  have hq' : ‖shift (((-τ : ℝ) : ℂ) • q)‖ ≤ L * (|τ| * N) := by
    rw [shift_smul (-τ) hq, norm_smul, Real.norm_eq_abs, abs_neg]
    exact (mul_le_mul_of_nonneg_left hNq (abs_nonneg _)).trans_eq (by ring)
  have hVw : v = w := by
    funext b
    have hPc := WickForm.action_dilation S B hL P' (A.form (shift ((τ : ℂ) • g))).quadraticPart
      (fun _ _ => rfl) (fun _ => rfl) rfl b S.vac
    rw [S.scaling_vac hL, A.wick_quadratic_smul S B hg] at hPc
    rw [mul_comm b τ] at hPc
    have hQb (u : KSpace.E) : (A.form (shift (((-τ : ℝ) : ℂ) • q))).quadraticPart.action S B b u =
        Q.quadraticPart.action S B ((-τ)*b) u := by
      rw [A.wick_quadratic_smul S B hq, mul_comm b (-τ)]
    change (S.scaling L).symm (Q.quadraticPart.action S B ((-τ)*b)
      (F.free t (P.quadraticPart.action S B (τ*b) S.vac))) = w b
    rw [← hPc, show t = L*T from rfl, S.free_scaling c.quantum hL,
      ← hQb, WickForm.action_pullback_dilation S B hL]
  obtain ⟨v₁, hv₁, hTaylor⟩ := rareReturn_quadratic_product_taylor S B P' Q' Cg Cq
    c.quantum T hP hQ D hD (fun m hm => hBound m hm hg') (fun m hm => hBound m hm hq')
  refine ⟨v₁, hVw.symm ▸ hv₁, ?_⟩
  intro b
  obtain ⟨phase, hPhase, hfactors⟩ := A.closing_free_wait_cubic_factor S B t hg b S.vac
  refine ⟨phase, hPhase, ?_⟩
  let y := A.W S B (-((b : ℂ) • q)) (F.free t (A.W S B ((b : ℂ) • g) S.vac))
  let d := (Q.quadraticPart.translated (shift X)).drift 1
  let s := L*b^2
  let J := |b| * s * K₀
  obtain ⟨u, hu, hnu⟩ := quadratic_product_graph_two S c.quantum B P' Q' Cg Cq hP hQ
    (hBound 2 (by decide) hg') (hBound 2 (by decide) hq') T b
  change Graph (F.energy.power (↑(2 : ℕ))) (w b) u at hu
  rw [← congrFun hVw b] at hu
  obtain ⟨a, ha, hna⟩ := hCubic hL B g q t τ N hN hgs hqs hNg hNq 1 b hu
  obtain ⟨a', ha', haN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1/2 : ℝ) ≤ ((1 : ℕ) : ℝ)) ha
  obtain ⟨z, hz, hzN⟩ := hTaylor b
  change Graph (F.energy.power (1/2)) (w b - (w 0 + (b : ℂ) • v₁)) z at hz
  rw [← congrFun hVw b, ← congrFun hVw 0] at hz
  have hy : y = phase • S.displacement (((b^2 : ℝ) : ℂ) • X)
      (S.M (((-τ)*b^3) • d) (S.scaling L (v b))) := by
    dsimp only [v]
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hfactors
  have hPhase₀ : phase ≠ 0 := by intro h; simp [h] at hPhase
  change F.energy.graphBound (1/2) ((S.scaling L).symm
    ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm (phase⁻¹ • y)) - (v 0 + (b : ℂ) • v₁)) _
  rw [hy, smul_smul, inv_mul_cancel₀ hPhase₀, one_smul, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨z + a', ?_, ?_⟩
  · have hSum := graphMem.mpr
      ((F.energy.power (1/2)).graph.add_mem (graphMem.mp hz) (graphMem.mp ha'))
    change Graph (F.energy.power (1/2)) ((v b - (v 0 + (b : ℂ) • v₁)) +
      ((S.scaling L).symm (S.M (((-τ)*b^3) • d) (S.scaling L (v b))) - v b)) (z + a') at hSum
    convert hSum using 1
    abel
  · have hJL : 0 ≤ J := by dsimp only [J, s, K₀]; positivity [hK 1]
    change ‖a‖ ≤ J * Real.exp J * ‖u‖ at hna
    have hA := haN.trans (hna.trans
      (mul_le_mul_of_nonneg_left hnu (mul_nonneg hJL (Real.exp_nonneg _))))
    rw [S.vac_norm, mul_one] at hzN
    exact (norm_add_le _ _).trans (add_le_add hzN hA)

end QG.Scalar.Fields
