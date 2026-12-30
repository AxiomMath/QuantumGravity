import QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment
import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedIntegralJets

/-! Integrable bounds for the differentiated native outer weight. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.NativeProbeRegularity
open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol NativeStageDifferentiation
open private scalar_affine pair_translate_affine from QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity

private abbrev ProbeOverlaps (m n : ℕ) := Fin m → Option (Fin n) → ℂ

private def quartic {m n : ℕ} (a : ProbeOverlaps m n × (Fin n → ℝ)) : ℝ :=
  (∑ i, ‖a.1 i none + ∑ l, (a.2 l : ℂ) * a.1 i (some l)‖ ^ 2) ^ 2

private theorem quartic_contDiff (m n k : ℕ) :
    ContDiff ℝ k (quartic (m := m) (n := n)) := by
  apply ContDiff.pow
  apply ContDiff.sum
  intro i _
  apply ContDiff.norm_sq ℂ
  have hc (q : Option (Fin n)) :
      ContDiff ℝ k (fun p : ProbeOverlaps m n × (Fin n → ℝ) => p.1 i q) :=
    (contDiff_apply ℝ ℂ q).comp ((contDiff_apply ℝ (Option (Fin n) → ℂ) i).comp contDiff_fst)
  exact (hc none).add (ContDiff.sum fun l _ =>
    (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ l).comp contDiff_snd)).mul (hc (some l)))

private theorem quartic_smul {m n : ℕ} (a : ProbeOverlaps m n) (p : Fin n → ℝ) (L : ℝ) :
    quartic (L • a, p) = L ^ 4 * quartic (a, p) := by
  unfold quartic
  have hEq (i : Fin m) :
      (L • a) i none + ∑ l, (p l : ℂ) * (L • a) i (some l) =
        L • (a i none + ∑ l, (p l : ℂ) * a i (some l)) := by
    simp only [Pi.smul_apply, Complex.real_smul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hEq, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [mul_pow, ← pow_mul]
  congr 1
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ L ^ 4)]

private theorem quartic_slice_jet_bound (m n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ closedBall (0 : ProbeOverlaps m n) 1,
      ∀ p ∈ closedBall (0 : Fin n → ℝ) 1,
        ‖iteratedFDeriv ℝ k (fun b => quartic (a, b)) p‖ ≤ C := by
  let K := closedBall (0 : ProbeOverlaps m n) 1 ×ˢ closedBall (0 : Fin n → ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hQ := quartic_contDiff m n k
  obtain ⟨C, hC⟩ := (hK.image (hQ.continuous_iteratedFDeriv le_rfl).norm).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun a ha p hp => ?_⟩
  let I := ContinuousLinearMap.inr ℝ (ProbeOverlaps m n) (Fin n → ℝ)
  let T := fun z : ProbeOverlaps m n × (Fin n → ℝ) => (a, (0 : Fin n → ℝ)) + z
  have hT : ContDiff ℝ k T := contDiff_const.add contDiff_id
  have hSlice : (fun b => quartic (a, b)) = (quartic ∘ T) ∘ I := by
    funext b
    simp [I, T]
  rw [hSlice, I.iteratedFDeriv_comp_right (hQ.comp hT) p le_rfl]
  change ‖(iteratedFDeriv ℝ k (fun z => quartic ((a, (0 : Fin n → ℝ)) + z))
      (I p)).compContinuousLinearMap (fun _ => I)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have he : (a, (0 : Fin n → ℝ)) + I p = (a,p) := by simp [I]
  rw [he]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ k quartic (a,p)‖ * ∏ _ : Fin k, (1 : ℝ) := by
      gcongr with i
      exact ContinuousLinearMap.norm_inr_le_one _ _ _
    _ ≤ max 0 C := by
      rw [Finset.prod_const_one, mul_one]
      exact (hC ⟨(a,p), ⟨ha,hp⟩, rfl⟩).trans (le_max_right _ _)

/-- The fourth moments of the actual centre and plane directions give a
single integrable envelope for every finite jet of the translated probe
weight. The parameter radius is one in the original finite-plane norm. -/
theorem affine_probePower_sq_jet_price {s : Schedule} {j n : ℕ} (S : Stage s j)
    {w : Amp} (hw : Amplitude w) {v : Fin n → Amp} (hv : ∀ l, Amplitude (v l)) :
    ∃ W : Space3 → ℝ, Integrable W ∧ (∀ y, 0 ≤ W y) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ closedBall (0 : Fin n → ℝ) 1, ∀ y : Space3,
        ‖iteratedFDeriv ℝ k
          (fun b : Fin n → ℝ => probePower S.probe (DS.translate y (w + ∑ l, b l • v l)) ^ 2) p‖
          ≤ C * W y := by
  let z (l : Option (Fin n)) : Amp := l.elim w v
  have hz (l : Option (Fin n)) : Amplitude (z l) := by
    cases l with
    | none => exact hw
    | some l => exact hv l
  let A (y : Space3) : ProbeOverlaps S.count n :=
    fun i l => pairAmp (S.probe i) (scalar (DS.translate y (z l)))
  let W (y : Space3) := ∑ i, ∑ l, ‖A y i l‖ ^ 4
  have hW (y : Space3) : 0 ≤ W y :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by positivity
  have hWi : Integrable W := by
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      integrable_scalar_probe_fourth (S.probes i).1 (hz l)
  refine ⟨W, hWi, hW, fun k => ?_⟩
  obtain ⟨C, hC, hBound⟩ := quartic_slice_jet_bound S.count n k
  refine ⟨C, hC, fun p hp y => ?_⟩
  have hEq (b : Fin n → ℝ) :
      probePower S.probe (DS.translate y (w + ∑ l, b l • v l)) ^ 2 = quartic (A y,b) := by
    unfold probePower quartic
    simp only [scalar_translate, scalar_affine,
      pair_translate_affine (S.probes _).1.1 (amplitude_scalar_part hw)
        (fun l => amplitude_scalar_part (hv l))]
    simp only [A, z, Option.elim, scalar_translate, Complex.real_smul]
  simp_rw [hEq]
  let L := Real.sqrt (Real.sqrt (W y))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hLp : L ^ 4 = W y := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hW y)]
  have hEntry (i : Fin S.count) (l : Option (Fin n)) : ‖A y i l‖ ≤ L := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hL (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hLp]
    calc
      _ ≤ ∑ j : Option (Fin n), ‖A y i j‖ ^ 4 :=
        Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg (A y i j)) 4) (Finset.mem_univ l)
      _ ≤ W y := Finset.single_le_sum (f := fun j : Fin S.count => ∑ o : Option (Fin n), ‖A y j o‖ ^ 4)
        (fun j _ => Finset.sum_nonneg fun o _ => pow_nonneg (norm_nonneg (A y j o)) 4)
        (Finset.mem_univ i)
  have hNormal : ‖L⁻¹ • A y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL)]
    by_cases h0 : L = 0
    · simp [h0]
    · exact (mul_le_mul_of_nonneg_left (hEntry i l) (inv_nonneg.mpr hL)).trans_eq
        (inv_mul_cancel₀ h0)
  have hScale (b : Fin n → ℝ) :
      quartic (A y,b) = (W y) • quartic (L⁻¹ • A y,b) := by
    by_cases h0 : L = 0
    · have hZero : A y = 0 := by
        funext i l
        exact norm_le_zero_iff.mp ((hEntry i l).trans_eq h0)
      rw [hZero, ← hLp, h0]
      simp [quartic]
    · have hA : L • (L⁻¹ • A y) = A y := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [smul_eq_mul, ← hLp, ← quartic_smul, hA]
  let F := fun b : Fin n → ℝ => quartic (L⁻¹ • A y,b)
  have hF : ContDiff ℝ k F := (quartic_contDiff S.count n k).comp (contDiff_const.prodMk contDiff_id)
  rw [funext hScale]
  change ‖iteratedFDeriv ℝ k (W y • F) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hF.contDiffAt]
  rw [norm_smul, Real.norm_of_nonneg (hW y), mul_comm]
  exact mul_le_mul_of_nonneg_right (hBound _ (mem_closedBall_zero_iff.mpr hNormal) p hp) (hW y)

/-- When the middle diagonal error has uniform coefficient-plane jet
prices, integrating the exact native outer weight preserves those
prices with the displayed spatial fourth-moment factor. -/
theorem weighted_affine_probe_bias_price {s : Schedule} {j n : ℕ} (S : Stage s j)
    {w : Amp} (hw : Amplitude w) {v : Fin n → Amp} (hv : ∀ l, Amplitude (v l)) :
    ∃ W : Space3 → ℝ, Integrable W ∧ ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (k : ℕ) {E : (Fin n → ℝ) × Space3 → ℝ} (hE : ContDiff ℝ k E)
        {D : ℕ → ℝ} (hD : ∀ i, 0 ≤ D i),
        (∀ i ≤ k, ∀ p ∈ ball (0 : Fin n → ℝ) 1, ∀ y : Space3,
          ‖iteratedFDeriv ℝ i (fun b => E (b, y)) p‖ ≤ D i) →
        ∀ {Q Fitted : (Fin n → ℝ) → ℝ},
          Q - Fitted =ᶠ[𝓝 0] (fun p => ∫ y : Space3,
            probePower S.probe (DS.translate y (w + ∑ l, p l • v l)) ^ 2 * E (p,y)) →
          ‖iteratedFDeriv ℝ k (Q - Fitted) 0‖ ≤
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C i * D (k - i))) * ∫ y, W y := by
  obtain ⟨W, hWi, hW, hC⟩ := affine_probePower_sq_jet_price S hw hv
  choose C hC₀ hPrice using hC
  refine ⟨W, hWi, C, hC₀, ?_⟩
  intro k E hE D hD hError Q Fitted hEq
  let P := fun b : (Fin n → ℝ) × Space3 => outerPower S (fun p => w + ∑ l, p l • v l) b ^ 2
  let U := ball (0 : Fin n → ℝ) 1
  let price (m : ℕ) := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C i * D (m - i))
  have hP : ContDiff ℝ k P := (affine_outerPower_contDiff S hw hv k).pow 2
  have hI (i : ℕ) : Integrable (fun y => price i * W y) := hWi.const_mul (price i)
  have hBound (m : ℕ) (hm : m ≤ k) (p : Fin n → ℝ) (hp : p ∈ U) (y : Space3) :
      ‖iteratedFDeriv ℝ m (fun b => P (b,y) * E (b,y)) p‖ ≤ price m * W y := by
    have hP' := hP.comp (contDiff_id.prodMk (contDiff_const (c := y)))
    have hE' := hE.comp (contDiff_id.prodMk (contDiff_const (c := y)))
    refine (norm_iteratedFDeriv_mul_le hP' hE' p (by exact_mod_cast hm)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hPi := hPrice i p (ball_subset_closedBall hp) y
    have hEi := hError (m - i) ((Nat.sub_le _ _).trans hm) p hp y
    calc
      _ ≤ (m.choose i : ℝ) * (C i * W y) * D (m - i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPi (by positivity)) hEi
          (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (hC₀ _) (hW _)))
      _ = _ := by ring
  have hJet := norm_iteratedFDeriv_of_translationIntegral_germ k isOpen_ball
    (mem_ball_self zero_lt_one : (0 : Fin n → ℝ) ∈ U) (hP.mul hE)
    (fun i _ => hI i) hBound hEq
  exact hJet.trans_eq (integral_const_mul _ _)

end QG.Scalar.Geometry.NativeProbeRegularity
