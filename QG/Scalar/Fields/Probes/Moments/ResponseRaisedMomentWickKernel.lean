import QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
import QG.Boson.GraphCore
import QG.Boson.Removal.Realizes

/-! Normal ordering and inverse-graph commutation for one shifted clipped
moment. The spectators retain their original sector law. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Boson.Removal QG.Spectral Recognition

open private J_join from QG.Boson.Removal.Ratio
open private J_meas J_pos raw_inverse_ae firstEnergy secondEnergy regularized conjugated
  from QG.Boson.Removal.GraphBounds
open private response_active_majorant responseActive_weight responseMomentPower_pos from QG.Scalar.Fields.Probes.Moments.ResponseWeightedNormal

variable {H : Hilbert}

private def clipSpectrum (S : Sectors H) : Spectrum H := responseMomentObservable.spectral S

private abbrev clip := responseRemovalLeg
private abbrev clipBound : ℝ := (2 : ℝ) ^ (23 / 15 : ℝ)

private theorem clip_le_bound (k : Space3) : clip k ≤ clipBound := by
  unfold clip responseRemovalLeg
  split
  · exact Real.rpow_le_rpow (norm_nonneg _) ‹‖k‖ ≤ 2› (by norm_num)
  · positivity

private theorem clipObservable_nonneg (n : ℕ) (k : Shell n) :
    0 ≤ responseMomentObservable.value n k :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => responseRemovalLeg_nonneg (k i)

private theorem clipSpectrum_nonnegative (S : Sectors H) : (clipSpectrum S).nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  change (clipSpectrum S).P (Set.Iio 0) v = 0
  apply (lawZero (clipSpectrum S) measurableSet_Iio v).mp
  change (responseMomentObservable.spectral S).law v (Set.Iio 0) = 0
  rw [responseMomentObservable.spectral_law S v, Measure.sum_apply _ measurableSet_Iio]
  refine (tsum_congr (g := fun _ => 0) fun i => ?_).trans tsum_zero

  rw [Measure.map_apply (responseMomentObservable.label_measurable i) measurableSet_Iio]
  have h : responseMomentObservable.label i ⁻¹' Set.Iio (0 : ℝ) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun k hk => (not_lt_of_ge (clipObservable_nonneg i.1 k)) hk
  rw [h, measure_empty]

private theorem clipMomentGraph_iff (S : Sectors H) (v w : H.E) :
    ResponseMomentGraph S 2 v w ↔ Graph ((clipSpectrum S).power 1) v w := by
  change ResponseMomentGraph S 2 v w ↔
    Graph ((responseMomentObservable.spectral S).mult (powerSymbol 1)) v w
  rw [responseMomentObservable.spectral_graph S (powerMeas 1) v w]
  have h (n : ℕ) (k : Shell n) :
      (responseMomentSector 2 k : ℂ) = powerSymbol 1 (responseMomentObservable.value n k) := by
    change ((Real.sqrt ((1 + responseMomentObservable.value n k)^2) : ℝ) : ℂ) =
      (((1 + responseMomentObservable.value n k) ^ (1 : ℝ) : ℝ) : ℂ)
    rw [Real.sqrt_sq (by linarith only [clipObservable_nonneg n k]), Real.rpow_one]
  unfold ResponseMomentGraph
  simp_rw [h]

private theorem clipInverse_waves (S : Sectors H) :
    InverseWaves S clip (graphInverse (clipSpectrum S)) := by
  intro m n v
  have hg := (graphInverse_iff (clipSpectrum_nonnegative S) m _ _).mpr
    (rfl : graphInverse (clipSpectrum S) m v = graphInverse (clipSpectrum S) m v)
  have hw := ((responseMomentObservable.spectral_graph S (powerMeas m) _ _).mp hg) n
  filter_upwards [hw] with k hk
  have hbase : 0 < 1 + responseMomentObservable.value n k := by
    linarith only [clipObservable_nonneg n k]
  rw [hk, smul_smul]
  have hcast : powerSymbol (m : ℝ) (responseMomentObservable.value n k) =
      (((1 + responseMomentObservable.value n k)^m : ℝ) : ℂ) := by
    simp only [powerSymbol, Real.rpow_natCast]
  change _ = ((((1 + responseMomentObservable.value n k)^m : ℝ) : ℂ)⁻¹ *
    powerSymbol (m : ℝ) (responseMomentObservable.value n k)) • _
  rw [hcast, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_pos hbase m).ne'), one_smul]

private theorem clipSpectrum_core {h : ℝ} (S : Sectors H) (hh : 0 < h) :
    S.AnnularCore h ((clipSpectrum S).power 1) := by
  let F := powerSymbol 1
  let A := (clipSpectrum S).power 1
  let r (n : ℕ) := F ∘ responseMomentObservable.value n
  have hm (n : ℕ) : Measurable (r n) := (powerMeas 1).comp (responseMomentObservable.measurable n)
  have hp (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : r n (k ∘ σ) = r n k := by
    simp [r, responseMomentObservable.perm]
  have hb (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n),
      (∀ j, ‖k j‖ ≤ R) → ‖r n k‖ ≤ C ^ (n + 1) := by
    have hB : 0 ≤ clipBound := by positivity
    have hC : 1 ≤ 1 + clipBound := by linarith
    refine ⟨1 + clipBound, hC, fun n k _ => ?_⟩
    change ‖(((1 + responseMomentObservable.value n k) ^ (1 : ℝ) : ℝ) : ℂ)‖ ≤ _
    rw [Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [clipObservable_nonneg n k])]
    have hs : responseMomentObservable.value n k ≤ n * clipBound := by
      change ∑ j : Fin n, clip (k j) ≤ _
      exact (Finset.sum_le_sum fun i _ => clip_le_bound (k i)).trans_eq (by simp)
    exact (add_le_add_right hs 1).trans
      ((one_add_mul_le_pow (by linarith : -2 ≤ clipBound) n).trans
        (pow_le_pow_right₀ hC (Nat.le_succ _)))
  have hg (v w : H.E) : Graph A v w ↔ ∀ n, ∀ᵐ k ∂volume, S.wave n w k = r n k • S.wave n v k :=
    responseMomentObservable.spectral_graph S (powerMeas 1) v w
  refine ⟨Submodule.span_le.mpr ?_, PowerCore.graph_approx S hh A r hm hp hb hg⟩
  rintro _ ⟨z, hz, rfl⟩
  exact PowerCore.expVec_mem_domain S hh A r hm hp hb hg hz

private theorem clip_scalar_ratios {d e n : ℕ} (h : d + e = 2)
    (a : Modes d) (b : Modes e) (x : Modes n) :
    let A := J clip (join a x)
    let B := J clip (join b x)
    let T := J clip x
    1 / B ≤ (1 + 2 * clipBound) / T ∧
      A / B ^ 2 ≤ (1 + 2 * clipBound) / T ∧
      |A / B - 1| ≤ (1 + 2 * clipBound) / T := by
  let T := J clip x
  let a₀ := ∑ i : Fin d, clip (a.1 i)
  let b₀ := ∑ i : Fin e, clip (b.1 i)
  have ht : 0 < T := J_pos responseRemovalLeg_nonneg x
  have ht₁ : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _)
  have ha₀ : 0 ≤ a₀ := Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _
  have hb₀ : 0 ≤ b₀ := Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _
  have ha : a₀ ≤ (d : ℝ) * clipBound :=
    (Finset.sum_le_sum fun i _ => clip_le_bound (a.1 i)).trans_eq (by simp)
  have hb : b₀ ≤ (e : ℝ) * clipBound :=
    (Finset.sum_le_sum fun i _ => clip_le_bound (b.1 i)).trans_eq (by simp)
  have hsum : a₀ + b₀ ≤ 2 * clipBound := by
    calc
      _ ≤ (d : ℝ) * clipBound + (e : ℝ) * clipBound := add_le_add ha hb
      _ = _ := by rw [← add_mul, ← Nat.cast_add, h]; norm_num
  have hB : 0 < T + b₀ := by positivity
  have hC : 1 ≤ 1 + 2 * clipBound := le_add_of_nonneg_right (by positivity)
  have hA : T + a₀ ≤ (1 + 2 * clipBound) * T := by
    nlinarith only [hsum, hb₀, mul_nonneg (show 0 ≤ clipBound by positivity) (sub_nonneg.mpr ht₁)]
  simp only [J_join]
  change 1 / (T + b₀) ≤ (1 + 2 * clipBound) / T ∧
    (T + a₀) / (T + b₀)^2 ≤ (1 + 2 * clipBound) / T ∧
    |(T + a₀) / (T + b₀) - 1| ≤ (1 + 2 * clipBound) / T
  refine ⟨(div_le_div_of_nonneg_left zero_le_one ht (by linarith)).trans
    (div_le_div_of_nonneg_right hC ht.le), ?_, ?_⟩
  · calc
      _ ≤ ((1 + 2 * clipBound) * T) / T ^ 2 := by
        exact (div_le_div_of_nonneg_right hA (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht)
            (pow_le_pow_left₀ ht.le (by linarith) _))
      _ = _ := by field_simp
  · rw [div_sub_one hB.ne', abs_div, abs_of_pos hB, add_sub_add_left_eq_sub]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
      rw [abs_of_nonneg ha₀, abs_of_nonneg hb₀]; linarith only [hsum])) hB.le).trans
      (div_le_div_of_nonneg_left (by positivity) ht (by linarith))

private theorem clip_kernel_realizes (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    {K : Modes d × Modes e → ℂ}
    (hK : MemLp K 2 ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    ∃ C ≥ (0 : ℝ), Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => symbol K (configuration u) (configuration v)) C := by
  let G := graphInverse (clipSpectrum S)
  let C := 1 + 2 * clipBound
  let D₀ (p : Modes d × Modes e) := ((responseEdgeFactor ^ (d + e) : ℝ) : ℂ) * responseWeightedModes K p
  let D (p : Modes d × Modes e) := (C : ℂ) * D₀ p
  let MT := regularized clip K
  let MU := conjugated clip 1 K
  let MQ : Removal.Kernel d e := fun _ p =>
    K p.1 * ((firstEnergy clip p ^ (1 : ℕ) / secondEnergy clip p ^ (1 : ℕ) - 1 : ℝ) : ℂ)
  let P (n : ℕ) := (Modes d × Modes e) × Modes n
  let μ (n : ℕ) := ((dm d).prod (dm e)).prod (dm n)
  let A (n : ℕ) : P n → ℝ := firstEnergy clip
  let B (n : ℕ) : P n → ℝ := secondEnergy clip
  have hD : MemLp D 2 ((dm d).prod (dm e)) := (hW.const_mul _).const_mul _
  have hA (n : ℕ) (p : P n) : 0 < A n p := J_pos responseRemovalLeg_nonneg _
  have hB (n : ℕ) (p : P n) : 0 < B n p := J_pos responseRemovalLeg_nonneg _
  have hAm (n : ℕ) : Measurable (A n) :=
    (J_meas responseRemovalLeg_measurable _).comp
      ((join_preserving d n).measurable.comp (measurable_fst.fst.prodMk measurable_snd))
  have hBm (n : ℕ) : Measurable (B n) :=
    (J_meas responseRemovalLeg_measurable _).comp
      ((join_preserving e n).measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have hMeas (n : ℕ) {q : P n → ℝ} (hq : Measurable q) :
      AEStronglyMeasurable (fun p => K p.1 * (q p : ℂ)) (μ n) :=
    hK.aestronglyMeasurable.comp_fst.mul
      (Complex.continuous_ofReal.measurable.comp hq).aestronglyMeasurable
  have hb (n : ℕ) {q : P n → ℝ} (hq : ∀ p, |q p| ≤ C / J clip p.2) :
      ∀ᵐ p ∂μ n, ‖K p.1 * (q p : ℂ)‖ ≤ ‖D p.1‖ * weight clip p.1.1 p.2 * weight clip p.1.2 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (response_active_majorant hSupport)] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht := J_pos responseRemovalLeg_nonneg p.2
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine (mul_le_mul_of_nonneg_left (hq p) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hp (div_nonneg hC ht.le)).trans_eq ?_)
    have hn : ‖D p.1‖ = C * ‖D₀ p.1‖ := by
      dsimp only [D]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    have hProd : responseMomentPower d p.2 * responseMomentPower e p.2 = J clip p.2 := by
      unfold responseMomentPower
      rw [← Real.sqrt_mul (pow_nonneg ht.le d), ← pow_add, h, Real.sqrt_sq ht.le]
    change ‖D₀ p.1‖ * _ * _ * (C / J clip p.2) =
      ‖D p.1‖ * weight clip p.1.1 p.2 * weight clip p.1.2 p.2
    rw [hn, ← responseActive_weight, ← responseActive_weight, ← hProd]
    field_simp [(responseMomentPower_pos d p.2).ne', (responseMomentPower_pos e p.2).ne']
  have hd : d ≤ 2 := by omega
  have he : e ≤ 2 := by omega
  have hMT (n : ℕ) : AEStronglyMeasurable (MT n) (μ n) :=
    hMeas n (measurable_const.div (hBm n))
  have hbT (n : ℕ) : ∀ᵐ p ∂μ n, ‖MT n p‖ ≤
      ‖D p.1‖ * weight clip p.1.1 p.2 * weight clip p.1.2 p.2 := hb n fun p => by
    rw [abs_of_nonneg (div_nonneg zero_le_one (hB n p).le)]
    exact (clip_scalar_ratios h p.1.1 p.1.2 p.2).1
  obtain ⟨T, hTn, hT⟩ := bounded_form (M := MT) S hd he responseRemovalLeg_nonneg
    responseRemovalLeg_measurable hD hMT hbT
  obtain ⟨U, hUn, hU⟩ := bounded_form (M := MU) S hd he responseRemovalLeg_nonneg
    responseRemovalLeg_measurable hD
    (fun n => hMeas n (((hAm n).pow_const 1).div ((hBm n).pow_const (1 + 1)))) (fun n =>
      hb n fun p => by
        rw [pow_one, abs_of_nonneg (div_nonneg (hA n p).le (sq_nonneg _))]
        exact (clip_scalar_ratios h p.1.1 p.1.2 p.2).2.1)
  obtain ⟨Q, hQn, hQ⟩ := bounded_form (M := MQ) S hd he responseRemovalLeg_nonneg
    responseRemovalLeg_measurable hD
    (fun n => hMeas n ((((hAm n).pow_const 1).div ((hBm n).pow_const 1)).sub measurable_const))
    (fun n => hb n fun p => by
      simp only [pow_one]
      exact (clip_scalar_ratios h p.1.1 p.1.2 p.2).2.2)
  let M := 9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))
  have hG : ∀ m, IsSelfAdjoint (G m) := graphInverse_self (clipSpectrum_nonnegative S)
  have hAdj (z v : H.E) : ⟪z,G 1 v⟫_ℂ = ⟪G 1 z,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, (hG 1).adjoint_eq]
  have hw := clipInverse_waves S
  have hrawL (n : ℕ) (z : H.E) :=
    (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 1 d n z)
  have hrawR (n : ℕ) (v : H.E) :=
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 1 e n v)
  have hpair (v w : H.E) : ⟪v,T w⟫_ℂ = normal S K v (G 1 w) := by
    rw [hT, Removal.form, Removal.normal]
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [hrawR n w] with p hp
    simp only [G, MT, entry, regularized, hp, pow_one, one_div, Complex.ofReal_inv, secondEnergy]
    ring
  refine ⟨M, by dsimp [M]; positivity, T, U, Q, hTn, hUn, hQn, ?_, ?_, ?_⟩
  · intro u v w hv
    rw [hpair, hv, normal_coherent S hK (config_valid u) (config_valid v)]
    rfl
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [hAdj, hT, hU]
    unfold Removal.form
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [hrawL n z, hrawR n v] with p hp hq
    simp only [G, MT, MU, regularized, conjugated, hp, hq, map_mul, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, pow_one, firstEnergy, secondEnergy]
    have ha := Complex.ofReal_ne_zero.mpr (hA n p).ne'
    change ((J clip (join p.1.1 p.2) : ℝ) : ℂ) ≠ 0 at ha
    field_simp [ha]
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [inner_sub_right, hAdj z (T v), hAdj z (Q (G 1 v)), hT, hT, hQ]
    have hInts := form_integrable_summable S hd he responseRemovalLeg_nonneg
      responseRemovalLeg_measurable hD hMT hbT
    have hl := hInts z (G 1 v)
    have hr := hInts (G 1 z) v
    unfold Removal.form
    rw [← hl.2.of_norm.tsum_sub hr.2.of_norm]
    apply tsum_congr
    intro n
    rw [← integral_sub (hl.1 n) (hr.1 n)]
    apply integral_congr_ae
    filter_upwards [hrawL n z, hrawR n v] with p hp hq
    simp only [G, MT, MQ, regularized, hp, hq, map_mul, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub,
      pow_one, firstEnergy, secondEnergy]
    have ha := Complex.ofReal_ne_zero.mpr (hA n p).ne'
    have hb := Complex.ofReal_ne_zero.mpr (hB n p).ne'
    change ((J clip (join p.1.1 p.2) : ℝ) : ℂ) ≠ 0 at ha
    change ((J clip (join p.1.2 p.2) : ℝ) : ℂ) ≠ 0 at hb
    field_simp [ha, hb]

end QG.Scalar.Fields
