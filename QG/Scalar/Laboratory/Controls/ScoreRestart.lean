import QG.Scalar.Laboratory.Controls.ScoreFinite
import QG.Scalar.Laboratory.Controls.ScoreConstants
import QG.Scalar.Laboratory.Controls.ScoreMesh

/-! The restart price of the physical untagged aperture quadratures. -/

noncomputable section

open MeasureTheory LineDeriv Filter
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Labels Canonical

/-- The discarded high slots can be represented by the ordinary zero
label before forming the low score. -/
theorem exists_muted_apertureScoreQuadratures {c : Constants} {x : Realized c}
    {w : Field x} {j d : ℕ} (Z : Aperture w j d) (z : Readings d) :
    ∃ A : ApertureScoreQuadratures Z z true, ∀ i, (Z.tag i).isSome → A.u i = 0 := by
  obtain ⟨A⟩ := exists_apertureScoreQuadratures Z z true
  let u : Fin d → Label := fun i => if (Z.tag i).isSome then 0 else A.u i
  refine ⟨⟨u, A.v, ?_, A.amplitude_v⟩, ?_⟩
  · intro i
    by_cases h : (Z.tag i).isSome
    · simp [u, h, apertureWeight, amplitude_zero_label]
    · simpa [u, h] using A.amplitude_u i
  · intro i h
    simp [u, h]

private theorem scoreModePrice_zero_tone (s : ℕ) (F : Space3 → ℂ) :
    scoreModePrice s 0 false false 0 F =
      eLpNorm (fun k => ((bracket k ^ s : ℝ) : ℂ) * F k) 1 volume +
        eLpNorm (fun k => ((bracket k ^ s : ℝ) : ℂ) * F k) 2 volume := by
  simp [scoreModePrice, scoreModeWeight]

private theorem transform_score_test_deriv (f : Test) (m : Axis) (k : Space3) :
    transform (↑(∂_{axis m} f : Test)) k = Complex.I * (k m : ℂ) * transform f k := by
  simp only [← Boson.Labels.transformSchwartz_apply, Boson.Labels.transformSchwartz_lineDeriv]

private theorem priceOf_zeroAmplitude {c : Constants} {j : ℕ} (a : Component) (m : Axis) (s : ℕ) :
    let Z := scoreRescaleLabel (apertureLength_pos c j) 0
    scoreModePrice s 0 false false 0 (transform (sliceComponent a Z.1)) = 0 ∧
    scoreModePrice s 0 false false 0 (transform (sliceComponent a Z.2)) = 0 ∧
    scoreModePrice s 0 false false 0 (transform (↑(∂_{axis m} (sliceComponent a Z.1) : Test))) = 0 := by
  let Z := scoreRescaleLabel (apertureLength_pos c j) 0
  have hq : sliceComponent a Z.1 = 0 := by
    ext k
    rw [(scoreRescaleLabel_apply (apertureLength_pos c j) 0 a k).1]
    simp
  have hp : sliceComponent a Z.2 = 0 := by
    ext k
    rw [(scoreRescaleLabel_apply (apertureLength_pos c j) 0 a k).2]
    simp
  change scoreModePrice _ _ _ _ _ (transform (sliceComponent a Z.1)) = 0 ∧
    scoreModePrice _ _ _ _ _ (transform (sliceComponent a Z.2)) = 0 ∧
    scoreModePrice _ _ _ _ _ (transform (↑(∂_{axis m} (sliceComponent a Z.1) : Test))) = 0
  rw [hq, hp, lineDerivOp_zero]
  simp [scoreModePrice, transform]

/-- All three untagged score prices, at the actual restart and its zero
carrier slope. The sum uses the same reading amplitudes for configuration,
momentum and all three spatial derivatives. -/
theorem apertureRestart_prices {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    {Z : Aperture w j d} {z : Readings d} (A : ApertureScoreQuadratures Z z true)
    (hmuted : ∀ i, (Z.tag i).isSome → A.u i = 0) (s : ℕ) (a : Component) :
    let U := A.data
    let B := ∑ i : Fin d, 2 * (scoreLowConstant c Z.R s *
      (‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹)))
    aNorm s (U.q a) ≤ B ∧ aNorm s (U.p a) ≤ B ∧
      ∀ m : Axis, aNorm s (modulationD 0 (U.q a) m) ≤ B := by
  let b := physicalS j * c.length
  let u := fun i => scoreRescaleLabel (apertureLength_pos c j) (A.u i)
  let v := fun i => scoreRescaleLabel (apertureLength_pos c j) (A.v i)
  let q : Fin d → Test := fun i => sliceComponent a (u i).1
  let p : Fin d → Test := fun i => sliceComponent a (u i).2
  let q' : Fin d → Test := fun i => sliceComponent a (v i).1
  let p' : Fin d → Test := fun i => sliceComponent a (v i).2
  let B : Fin d → ℝ≥0∞ := fun i => 2 * (scoreLowConstant c Z.R s *
    (‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹)))
  have hrows (i : Fin d) (m : Axis) :
      scoreModePrice s 0 false false 0 (transform (q i)) ≤ B i ∧
      scoreModePrice s 0 false false 0 (transform (p i)) ≤ B i ∧
      scoreModePrice s 0 false false 0 (transform (↑(∂_{axis m} (q i) : Test))) ≤ B i := by
    cases hi : Z.tag i with
    | none =>
      have hAmp : amplitude c.hbar (A.u i) = z i • Z.f i := by
        simpa [apertureWeight, hi] using A.amplitude_u i
      have hq (k : Space3) : q i k = sliceComponent a (A.u i).1 (b • k) :=
        (scoreRescaleLabel_apply (apertureLength_pos c j) (A.u i) a k).1
      have hp (k : Space3) : p i k = b * sliceComponent a (A.u i).2 (b • k) :=
        (scoreRescaleLabel_apply (apertureLength_pos c j) (A.u i) a k).2
      have hq' : (q i : Function3) = fun k => sliceComponent a (A.u i).1 (b • k) := funext hq
      have hp' : (p i : Function3) = fun k => b * sliceComponent a (A.u i).2 (b • k) := funext hp
      have hD : (fun k => ((bracket k ^ s : ℝ) : ℂ) * transform (↑(∂_{axis m} (q i) : Test)) k) =
          fun k => Complex.I * (k m : ℂ) *
            (((bracket k ^ s : ℝ) : ℂ) * transform (fun r => sliceComponent a (A.u i).1 (b • r)) k) := by
        funext k
        rw [transform_score_test_deriv, hq']
        ring
      simp only [scoreModePrice_zero_tone, hD, hq', hp']
      exact apertureLow_weighted_rows Z hi (A.u i) (z i) hAmp s a m
    | some tag =>
      have hz : A.u i = 0 := hmuted i (by simp [hi])
      rcases priceOf_zeroAmplitude (c := c) (j := j) a m s with ⟨hq, hp, hd⟩
      exact ⟨by simp [q, u, hz, hq],
        by simp [p, u, hz, hp],
        by simp [q, u, hz, hd]⟩
  have hsum (f g : Fin d → Test)
      (h : ∀ i, scoreModePrice s 0 false false 0 (transform (f i)) ≤ B i) :
      aNorm s (scoreProfile 0 (fun _ => 0) f g) ≤ ∑ i, B i := by
    refine (aNorm_scoreProfile_le_zero_split 0 (fun _ => 0) f g s false false false).trans ?_
    simp only [ite_true]
    exact Finset.sum_le_sum fun i _ => h i
  change aNorm s (scoreProfile 0 (fun _ => 0) q q') ≤ ∑ i, B i ∧
    aNorm s (scoreProfile 0 (fun _ => 0) p p') ≤ ∑ i, B i ∧
    ∀ m : Axis, aNorm s (modulationD 0 (scoreProfile 0 (fun _ => 0) q q') m) ≤ ∑ i, B i
  refine ⟨hsum q q' (fun i => (hrows i 0).1),
    hsum p p' (fun i => (hrows i 0).2.1), fun m => ?_⟩
  rw [modulationD_scoreProfile]
  exact hsum _ _ fun i => (hrows i m).2.2

theorem apertureReading_norm_le {d : ℕ} {z : Readings d} {R : ℝ} (hR : 0 ≤ R)
    (hz : radiusSq z ≤ R^2) (i : Fin d) : ‖z i‖ ≤ R := by
  have h := (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
  exact le_of_sq_le_sq h hR

theorem apertureReading_sub_norm_le {d : ℕ} {y z : Readings d} {R : ℝ} (hR : 0 ≤ R)
    (hy : radiusSq y ≤ R^2) (hz : radiusSq z ≤ R^2) (i : Fin d) :
    ‖(y-z) i‖ ≤ 2 * R := by
  change ‖y i - z i‖ ≤ _
  have h := (norm_sub_le (y i) (z i)).trans
    (add_le_add (apertureReading_norm_le hR hy i) (apertureReading_norm_le hR hz i))
  exact h.trans_eq (two_mul R).symm

/-- The whole low score price is bounded by one fixed polynomial of the
aperture dimensions times the inverse physical scale. -/
theorem apertureRestart_price_poly (c : Constants) (s : ℕ) :
    ∃ C > 0, ∀ {x : Realized c} {w : Field x} {j d : ℕ}
      {Z : Aperture w j d} {z : Readings d} (A : ApertureScoreQuadratures Z z true),
      (∀ i, (Z.tag i).isSome → A.u i = 0) → (∀ i, ‖z i‖ ≤ 2 * Z.R) →
      ∀ a : Component, let U := A.data
        aNorm s (U.p a) + aNorm s (U.q a) + ∑ m, aNorm s (modulationD 0 (U.q a) m) ≤
          ENNReal.ofReal (C * (1 + Z.R + (d : ℝ))^(s+6) * (physicalS j)⁻¹) := by
  obtain ⟨K, hK, hpoly⟩ := scoreConstants_poly c s
  refine ⟨20*K, by positivity, ?_⟩
  intro x w j d Z z A hm hz a
  let R := Z.R
  let J := 1 + R + (d : ℝ)
  let S := physicalS j
  let C := 4 * K * R ^ (s+4) * R * S⁻¹
  have hR : 1 ≤ R := Z.finite.1
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hS : 0 < S := physicalS_pos_score j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let B : ℝ≥0∞ := ∑ i : Fin d, 2 * (scoreLowConstant c R s *
    (‖z i‖ₑ * ENNReal.ofReal S⁻¹))
  obtain ⟨hq, hp, hD⟩ := apertureRestart_prices A hm s a
  have hB : B ≤ ENNReal.ofReal ((d : ℝ) * C) := by
    calc
      _ ≤ ∑ _ : Fin d, ENNReal.ofReal C := by
        apply Finset.sum_le_sum
        intro i _
        have hf := ENNReal.ofReal_le_ofReal (hz i)
        rw [ofReal_norm] at hf
        calc
          _ ≤ 2 * (ENNReal.ofReal (K * R^(s+4)) *
            (ENNReal.ofReal (2*R) * ENNReal.ofReal S⁻¹)) := by
              exact mul_le_mul' le_rfl (mul_le_mul' (hpoly R hR).1 (mul_le_mul' hf le_rfl))
          _ = _ := by
            rw [← ENNReal.ofReal_mul (show 0 ≤ 2*R by positivity),
              ← ENNReal.ofReal_mul (show 0 ≤ K * R^(s+4) by positivity),
              ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            dsimp [C]
            ring
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC)]; simp [nsmul_eq_mul]
  have hRJ : R ≤ J := by unfold J; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hdJ : (d : ℝ) ≤ J := by unfold J; linarith
  have hpol : (d : ℝ) * R^(s+4) * R ≤ J^(s+6) := by
    calc
      _ ≤ J * J^(s+4) * J := by gcongr
      _ = _ := by rw [show s+6 = (s+4)+2 by omega, pow_add]; ring
  have hDsum : (∑ m : Axis, aNorm s (modulationD 0 (A.data.q a) m)) ≤ 3 * B := by
    exact (Finset.sum_le_sum (fun m _ => hD m)).trans_eq (by simp [Axis, nsmul_eq_mul, B, R, S])
  calc
    _ ≤ B + B + 3 * B := add_le_add (add_le_add hp hq) hDsum
    _ = 5 * B := by ring
    _ ≤ 5 * ENNReal.ofReal ((d : ℝ) * C) := mul_le_mul' le_rfl hB
    _ ≤ _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      change 5 * ((d : ℝ) * C) ≤ 20 * K * J^(s+6) * S⁻¹
      calc
        _ = (20*K) * ((d : ℝ) * R^(s+4) * R) * S⁻¹ := by dsimp [C]; ring
        _ ≤ _ := by gcongr

/-- A priced, growing mesh yields the original restart input on precisely
the differences of the two bounded physical readings. -/
theorem eventually_apertureRestartInput {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (Z : ∀ j, Aperture w j (d j))
    (hm : ∀ᶠ j in atTop, pricedMesh (Z j) (n j) (q j) (steps j) (ξ j))
    (hq : Tendsto q atTop atTop) :
    ∀ᶠ j in atTop, ∀ y z : Readings (d j),
      radiusSq y ≤ (Z j).R^2 → radiusSq z ≤ (Z j).R^2 →
      ∀ δ : ℝ, 0 ≤ δ → ∃ v, liftScores (Z j) (y-z) true v ∧ RestartInput (physicalS j) δ v := by
  obtain ⟨C, hC, hpoly⟩ := apertureRestart_price_poly c 25
  let N : ℕ → ℝ := fun j => 1 + (Z j).R + (d j : ℝ)
  have hN := eventually_pricedMesh_size Z hm
  have hscale := eventually_score_price_scales (25+6) hN hq hC.le zero_lt_one
  filter_upwards [hscale] with j h jY jZ hy hz δ hδ
  obtain ⟨A, hA⟩ := exists_muted_apertureScoreQuadratures (Z j) (jY-jZ)
  have hread := apertureReading_sub_norm_le (zero_le_one.trans (Z j).finite.1) hy hz
  have hprice (a : Component) := (hpoly A hA hread a).trans (ENNReal.ofReal_le_ofReal (h.2.2 δ hδ))
  exact ⟨A.data, A.physical.1, scoreData_restartInput _ _ hprice⟩

end QG.Scalar.Laboratory
