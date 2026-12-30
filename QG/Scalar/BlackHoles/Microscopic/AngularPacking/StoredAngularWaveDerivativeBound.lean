import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularEnvelopeJets

/-! Consume the angular Cartesian jet estimate in the literal stored wave. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding
open QG.Canonical.BindingRanges
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.StoredAngularWaveDerivativeBound

open StoredPartnerColumns (count)
open StoredAngularUniformOpening (width)
open StoredAngularUniformCut (fixedWeights fixedWeights_smooth)
open StoredAngularEnvelopeJets (envelope envelope_derivative_bound opening_price_le_mass)
open StoredAngularProfiles (factor wave wave_derivative_integrable)
open StoredPartnerRegularity (shape_contDiffAt)
open StoredPolygonCoordinates (length_pos)
open private shell_finrank from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularNormalization
open private opening_price_pos opening_constant_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningNormalization
open private width_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening
open private factor_smooth from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularProfiles

/-- A Cartesian angular-jet supplier for the original Haar-normalized
basis gives the squared (L^2) jet estimate of the actual stored wave.
The exponent (2(3n-2+A)+3n) is independent of derivative order. -/
theorem wave_derivative_integral_bound (c : Constants) (odd : Bool) (C : ℝ) (A q : ℕ)
    (L : ℕ → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∃ K ≥ (0 : ℝ),
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ : ℝ}
        {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ)
        (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m),
        threshold s ≤ m → 0 ≤ τ → τ ≤ 7/36 →
        (∀ i ≤ q, ∀ j : Fin D.n × Bool, ∀ k ∈
          tsupport (envelope (τ := τ) P hports hdesign hm odd).envelope.fn,
          ‖iteratedFDeriv ℝ i (fun u => factor (W := fixedWeights odd) (odd := odd) D j (shape u)) k‖ ≤
            L i * m^A * ((Jp s : ℝ)/P.d.partner)^i) →
        ∀ j : Fin D.n × Bool,
        (∫ k, ‖iteratedFDeriv ℝ q (wave D (envelope (τ := τ) P hports hdesign hm odd).envelope j) k‖^2) ≤
          K * m^(2*(3*count odd-2+A)+3*count odd) *
            (((width odd P.d.partner m τ C)⁻¹ + (Jp s : ℝ)/P.d.partner)^(2*q)) := by
  choose E hE henv using envelope_derivative_bound c odd C
  by_cases hC : 0 < C
  · let p := 3*count odd-2
    let N := 3*count odd
    let S := 2*C/c.length+1
    let V := (volume : Measure (Shell (count odd))).real (ball 0 1)
    let coeff (i : ℕ) : ℝ := (q.choose i : ℝ)*E i * L (q-i)
    have hc (i : ℕ) : 0 ≤ coeff i := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hE i)) (hL _)
    let Q := ∑ i ∈ Finset.range (q+1), coeff i
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => hc i
    have hS : 0 < S := by dsimp [S]; have := length_pos c; positivity
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    refine ⟨S^N * V * Q^2, by positivity, ?_⟩
    intro x w f J F B s m τ μ P D hp hd hm hthreshold hτ₀ hτ hangular j
    let U := (envelope (τ := τ) P hp hd hm odd).envelope
    let W := wave D U j
    let G := fun k : Shell (count odd) => factor (W := fixedWeights odd) (odd := odd) D j (shape k)
    let δ := width odd P.d.partner m τ C
    let T := (Jp s : ℝ)/P.d.partner
    let R := δ⁻¹ + T
    have he := opening_price_pos P
    have hδ : 0 < δ := width_pos he hm hC odd
    have hT : 0 ≤ T := div_nonneg (Nat.cast_nonneg _) he.le
    have hR : 0 ≤ R := add_nonneg (inv_nonneg.mpr hδ.le) hT
    have hsub : tsupport W ⊆ tsupport U.fn := tsupport_mul_subset_left
    have hWsub : ∀ k, iteratedFDeriv ℝ q W k ≠ 0 → k ∈ tsupport U.fn :=
      fun _ hk => hsub (support_iteratedFDeriv_subset q hk)
    have hpt (k : Shell (count odd)) (hk : k ∈ tsupport U.fn) :
        ‖iteratedFDeriv ℝ q W k‖ ≤ Q * m^(p+A) * R^q := by
      have hreg := U.regular hk
      have hG : ContDiffAt ℝ ∞ G k :=
        (factor_smooth D (fixedWeights_smooth odd) j (U.oriented k hk)).comp k
          (shape_contDiffAt hreg.2.1 hreg.2.2.1.ne')
      obtain ⟨v, hv, hGv⟩ := hG.contDiffOn (m := q) (by simp) (by simp)
      obtain ⟨u, huv, hop, hku⟩ := _root_.mem_nhds_iff.mp hv
      have hf : ContDiffOn ℝ q U.fn u := (U.smooth.of_le (by simp)).contDiffOn
      have hjet := norm_iteratedFDerivWithin_mul_le hf (hGv.mono huv) hop.uniqueDiffOn hku
        (n := q) (by simp)
      simp_rw [iteratedFDerivWithin_of_isOpen _ hop hku] at hjet
      have hf' (i : ℕ) : ‖iteratedFDeriv ℝ i U.fn k‖ ≤ E i * m^p * R^i :=
        (henv i P hp hd hm hthreshold hτ₀ hτ k).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (le_add_of_nonneg_right hT) _)
          (mul_nonneg (hE i) (pow_nonneg hm.le _)))
      have hg' (i : ℕ) (hi : i ≤ q) : ‖iteratedFDeriv ℝ i G k‖ ≤ L i * m^A * R^i :=
        (hangular i hi j k hk).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hT (le_add_of_nonneg_left (inv_nonneg.mpr hδ.le)) _)
          (mul_nonneg (hL i) (pow_nonneg hm.le _)))
      change ‖iteratedFDeriv ℝ q (fun k => U.fn k * G k) k‖ ≤ _
      calc
        _ ≤ ∑ i ∈ Finset.range (q+1), (q.choose i : ℝ) *
              (E i * m^p * R^i) * (L (q-i) * m^A * R^(q-i)) := hjet.trans
          (Finset.sum_le_sum fun i _ => mul_le_mul
            (mul_le_mul_of_nonneg_left (hf' i) (Nat.cast_nonneg _))
            (hg' (q-i) (Nat.sub_le _ _)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hE i) (pow_nonneg hm.le _)) (pow_nonneg hR _))))
        _ = _ := by
          change _ = (∑ i ∈ Finset.range (q+1), coeff i) * m^(p+A) * R^q
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          have hii : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : R^i * R^(q-i) = R^q := by rw [← pow_add, Nat.add_sub_of_le hii]
          calc
            _ = coeff i * (m^p*m^A) * (R^i*R^(q-i)) := by dsimp [coeff]; ring
            _ = _ := by rw [hpow, ← pow_add]
    let O := ball (0 : Shell (count odd)) (S*m)
    have hO {k : Shell (count odd)} (hk : k ∈ tsupport U.fn) : k ∈ O := by
      have hball := ((envelope (τ := τ) P hp hd hm odd).scaled k hk).1
      have hprice := opening_price_le_mass P hp hd hthreshold
      have hle : P.d.partner/c.length*2 ≤ (2*C/c.length)*m := by
        calc
          _ ≤ (C*m)/c.length*2 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hprice (length_pos c).le) (by norm_num)
          _ = _ := by ring
      rw [show k ∈ O ↔ ‖k‖ < S*m by simp [O, Metric.mem_ball, dist_zero_right]]
      apply (hball.trans hle).trans_lt
      dsimp [S]
      linarith only [hm, add_mul (2*C/c.length) 1 m, one_mul m]
    let Y := (Q * m^(p+A) * R^q)^2
    let g (k : Shell (count odd)) := ‖iteratedFDeriv ℝ q W k‖^2
    have hle : g ≤ O.indicator (fun _ => Y) := by
      intro k
      by_cases hk : iteratedFDeriv ℝ q W k = 0
      · have hn : 0 ≤ O.indicator (fun _ => Y) k := indicator_nonneg (fun _ _ => sq_nonneg _) _
        simpa only [g, hk, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using hn
      · have hs := hWsub k hk
        rw [indicator_of_mem (hO hs)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt k hs) 2
    have hIg : Integrable g volume := wave_derivative_integrable D U (fixedWeights_smooth odd) q j
    have hIy : Integrable (O.indicator (fun _ => Y)) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
    have hI := integral_mono hIg hIy hle
    rw [integral_indicator_const Y measurableSet_ball, smul_eq_mul] at hI
    have hvol : (volume : Measure (Shell (count odd))).real O = (S*m)^N * V := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ (mul_pos hS hm), shell_finrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hS.le hm.le) _)]
      rfl
    rw [hvol] at hI
    change _ ≤ S^N * V * Q^2 * m^(2*(p+A)+N) * R^(2*q)
    calc
      _ ≤ (S*m)^N * V * (Q * m^(p+A) * R^q)^2 := hI
      _ = _ := by
        rw [mul_pow S, mul_pow (Q * m^(p+A)), mul_pow Q, ← pow_mul m (p+A) 2,
          ← pow_mul R q 2, mul_comm (p+A) 2, mul_comm q 2, pow_add m (2*(p+A)) N]
        ring
  · exact ⟨0, le_rfl, fun P _ hp => (hC (opening_constant_pos P hp)).elim⟩

end QG.Scalar.Microscopic.StoredAngularWaveDerivativeBound
