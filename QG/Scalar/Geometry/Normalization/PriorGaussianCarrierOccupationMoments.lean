import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierAverage

/-! Finite total occupation follows from the same density's exact Weyl characteristic. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

variable {m n : ℕ} {p : Prior} {S : Tangent} {H : Hilbert} {ħ : ℝ}

private theorem gaussianWeylWeight_mass :
    (∫ z : PhaseLabel m, gaussianWeylWeight z) = Real.pi ^ m := by
  simp only [gaussianWeylWeight, carrierRadius, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun _ : PhaseIndex m => fun x : ℝ => Real.exp (-x ^ 2))]
  simp only [show ∀ x : ℝ, -(x ^ 2) = -1 * x ^ 2 by intro; ring, integral_gaussian,
    div_one, Finset.prod_const, Finset.card_univ, PhaseIndex, Fintype.card_sum, Fintype.card_fin,
    ← two_mul, pow_mul, Real.sq_sqrt Real.pi_pos.le]

private theorem gaussianWeylWeight_radius_integrable :
    Integrable (fun z : PhaseLabel m => gaussianWeylWeight z * carrierRadius z) := by
  apply ((integrable_carrierGaussian (m := m) (a := 1 / 2) (by norm_num)).const_mul 2).mono'
    (gaussianWeylWeight_continuous.mul
      (by unfold carrierRadius; fun_prop : Continuous (carrierRadius (m := m)))).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change ‖gaussianWeylWeight z * carrierRadius z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ gaussianWeylWeight z from Real.exp_nonneg _) (carrierRadius_nonneg z))]
    let r := carrierRadius z
    change Real.exp (-r) * r ≤ 2 * Real.exp (-(1/2) * r)
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r / 2)) (Real.exp_nonneg (-r))
    rw [← Real.exp_add] at h
    rw [show r / 2 + -r = -(1/2) * r by ring] at h
    nlinarith [Real.exp_nonneg (-r)]

private theorem abs_label_le_radius (z : PhaseLabel m) (i j : PhaseIndex m) :
    |z i * z j| ≤ carrierRadius z := by
  have hi : (z i) ^ 2 ≤ carrierRadius z := Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hj : (z j) ^ 2 ≤ carrierRadius z := Finset.single_le_sum (f := fun k => z k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [abs_mul]
  nlinarith [sq_abs (z i), sq_abs (z j), sq_nonneg (|z i| - |z j|)]

theorem covariance_le_radius (Q : Matrix (PhaseIndex m) (PhaseIndex m) ℝ)
    (t : ℝ) (z : PhaseLabel m) :
    (t • z) ⬝ᵥ Q *ᵥ (t • z) ≤
      t ^ 2 * ((∑ i, ∑ j, |Q i j|) * carrierRadius z) := by
  have hh (i j : PhaseIndex m) :
      (t * z i) * (Q i j * (t * z j)) ≤ t ^ 2 * (|Q i j| * carrierRadius z) := by
    calc
      _ = t ^ 2 * (Q i j * (z i * z j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        calc
          _ ≤ |Q i j * (z i * z j)| := le_abs_self _
          _ = |Q i j| * |z i * z j| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (abs_label_le_radius z i j) (abs_nonneg _)) (sq_nonneg _)
  simp only [dotProduct, mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh i j

theorem carrierState_average (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D))
    (ρ : Density (fockCarrier F (carrier D))) {t : ℝ} (ht : t ^ 2 ≤ 1)
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) :
    (∫ z : PhaseLabel m, gaussianWeylWeight z *
        Real.exp (-(gaussian p n S (ampLabel D b (t • z)) / 2))) =
      (Real.pi / (1 + t ^ 2 / 2)) ^ m *
        ∫ e : ℝ, gaussianWeylRate t ^ max 0 e
          ∂Measure.sum (fun i => F.number.law (ρ.vec i : H.E)) := by
  let σ : State H := ⟨fun i => (ρ.vec i : H.E), ρ.trace_one⟩
  let w (i : ℕ) (z : PhaseLabel m) : ℂ := (gaussianWeylWeight z : ℂ) *
    ⟪σ.vec i,F.D (ampLabel D b (t • z)) (σ.vec i)⟫_ℂ
  have hw (i : ℕ) (z : PhaseLabel m) : ‖w i z‖ ≤ ‖σ.vec i‖ ^ 2 * gaussianWeylWeight z := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ gaussianWeylWeight z from Real.exp_nonneg _), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    simpa only [(F.D _).norm_map, pow_two] using
      (norm_inner_le_norm (σ.vec i) (F.D (ampLabel D b (t • z)) (σ.vec i)))
  have hwI (i : ℕ) : Integrable (w i) := by
    apply (integrable_gaussianWeylWeight.const_mul (‖σ.vec i‖ ^ 2)).mono'
    · exact (Complex.continuous_ofReal.comp gaussianWeylWeight_continuous).mul
          ((innerSL ℂ (σ.vec i)).continuous.comp
            (carrierWeyl_column_continuous F D b t (σ.vec i))) |>.aestronglyMeasurable
    · exact ae_of_all _ (hw i)
  have hsum : Summable (fun i => ∫ z, ‖w i z‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (σ.trace_one.summable.mul_right (∫ z : PhaseLabel m, gaussianWeylWeight z))
    rw [← integral_const_mul]
    exact integral_mono (hwI i).norm (integrable_gaussianWeylWeight.const_mul _) (hw i)
  have hread (z : PhaseLabel m) : (∑' i, w i z) = (gaussianWeylWeight z : ℂ) *
      Complex.exp (-(gaussian p n S (ampLabel D b (t • z)) / 2 : ℝ) : ℂ) := by
    simp only [w, tsum_mul_left]
    congr 1
    rw [← hρ _ (ampLabel_valid D b _) (by rw [ampLp_ampLabel]; exact (b.repr.symm _).property)]
    apply tsum_congr
    intro i
    change ⟪(ρ.vec i : H.E),_⟫_ℂ = ⟪ρ.vec i,
      (fockCarrier F (carrier D)).orthogonalProjectionOnto
        (F.D (ampLabel D b (t • z)) (ρ.vec i : H.E))⟫_ℂ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hT := (hasSum_integral_of_summable_integral_norm hwI hsum).tsum_eq
  simp_rw [hread] at hT
  have hentries (i : ℕ) := gaussianWeylAverage_entry F D b ht (σ.vec i) (σ.vec i)
    (ρ.vec i).property (ρ.vec i).property
  change (∑' i, ∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) *
    ⟪σ.vec i,F.D (ampLabel D b (t • z)) (σ.vec i)⟫_ℂ) = _ at hT
  simp_rw [hentries] at hT
  rw [tsum_mul_left] at hT
  change ((Real.pi / (1 + t ^ 2 / 2)) ^ m : ℝ) *
    σ.read (F.number.bounded (dampOccupation (gaussianWeylRate t))) = _ at hT
  rw [Witness.readSpectral σ F.number
    (dampOccupation_bounded (gaussianWeylRate_pos ht) (gaussianWeylRate_le_one _))] at hT
  simp only [dampOccupation, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    integral_complex_ofReal] at hT
  exact Complex.ofReal_injective hT.symm

private theorem carrierState_occupation_deficit (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) :
    ∃ C ≥ (0 : ℝ), ∀ t : ℝ, t ^ 2 ≤ 1 →
      1 - (∫ e : ℝ, gaussianWeylRate t ^ max 0 e
          ∂Measure.sum (fun i => F.number.law (ρ.vec i : H.E))) ≤ C * t ^ 2 := by
  let σ : State H := ⟨fun i => (ρ.vec i : H.E), ρ.trace_one⟩
  let μ := Witness.stateLaw σ F.number
  let Q := finiteCovariance D b
  let K := (∑ i, ∑ j, |Q i j|) / 2
  let A := ∫ z : PhaseLabel m, gaussianWeylWeight z * carrierRadius z
  let W := Real.pi ^ m
  have hK : 0 ≤ K := by unfold K; positivity
  have hA : 0 ≤ A := integral_nonneg fun z => mul_nonneg (Real.exp_nonneg _) (carrierRadius_nonneg z)
  have hW : 0 < W := pow_pos Real.pi_pos _
  refine ⟨K * A / W, by positivity, ?_⟩
  intro t ht
  let f (z : PhaseLabel m) := (t • z) ⬝ᵥ Q *ᵥ (t • z)
  have hval (z : PhaseLabel m) :
      gaussian p n S (ampLabel D b (t • z)) = f z :=
    finiteCovariance_value D b (ampLabel_valid D b _) _ rfl
  let g (z : PhaseLabel m) := gaussianWeylWeight z * Real.exp (-(f z / 2))
  have hf (z : PhaseLabel m) : 0 ≤ f z := by rw [← hval]; unfold gaussian; positivity
  have hgI : Integrable g := by
    apply integrable_gaussianWeylWeight.mono'
    · unfold g f gaussianWeylWeight carrierRadius dotProduct mulVec
      exact (by fun_prop : Continuous _) |>.aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        change ‖gaussianWeylWeight z * Real.exp (-(f z / 2))‖ ≤ gaussianWeylWeight z
        rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ gaussianWeylWeight z from Real.exp_nonneg _) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hf z]))
  have hpoint (z : PhaseLabel m) : gaussianWeylWeight z - g z ≤
      (K * t ^ 2) * (gaussianWeylWeight z * carrierRadius z) := by
    have h := Real.add_one_le_exp (-(f z / 2))
    have hb := covariance_le_radius Q t z
    have hb' : f z / 2 ≤ K * t ^ 2 * carrierRadius z := by
      dsimp only [f, K]
      linarith only [hb]
    have hc := mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (-(f z / 2)) ≤ K * t ^ 2 * carrierRadius z by linarith)
      (show 0 ≤ gaussianWeylWeight z from Real.exp_nonneg _)
    dsimp only [g]
    nlinarith only [hc]
  have hdef := integral_mono (integrable_gaussianWeylWeight.sub hgI)
    (gaussianWeylWeight_radius_integrable.const_mul (K * t ^ 2)) hpoint
  change (∫ z : PhaseLabel m, gaussianWeylWeight z - g z) ≤ _ at hdef
  rw [integral_sub integrable_gaussianWeylWeight hgI, integral_const_mul, gaussianWeylWeight_mass] at hdef
  have hEq := carrierState_average F D b ρ ht hρ
  simp_rw [hval] at hEq
  let J := ∫ e : ℝ, gaussianWeylRate t ^ max 0 e ∂μ
  change ∫ z, g z = (Real.pi / (1 + t ^ 2 / 2)) ^ m * J at hEq
  have hJ : 0 ≤ J := integral_nonneg fun e => Real.rpow_nonneg (gaussianWeylRate_pos ht).le _
  have hscale : (Real.pi / (1 + t ^ 2 / 2)) ^ m ≤ W := by
    apply pow_le_pow_left₀ (by positivity) _ _
    apply div_le_self Real.pi_pos.le
    linarith [sq_nonneg t]
  have hdef' : W * (1 - J) ≤ (K * t ^ 2) * A := by
    have hh := mul_le_mul_of_nonneg_right hscale hJ
    rw [hEq] at hdef
    change W - _ ≤ _ at hdef
    linarith only [hdef, hh]
  change 1 - J ≤ K * A / W * t ^ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hW]
  linarith only [hdef']

theorem stateLaw_number_ae_nat (F : Fock H ħ) (σ : State H) :
    ∀ᵐ e ∂Witness.stateLaw σ F.number, e ∈ Set.range (fun k : ℕ => (k : ℝ)) := by
  let E := Set.range (fun k : ℕ => (k : ℝ))
  have hE : MeasurableSet E := (Set.countable_range _).measurableSet
  change ∀ᵐ e ∂Witness.stateLaw σ F.number, e ∈ E
  rw [ae_iff]
  change Witness.stateLaw σ F.number Eᶜ = 0
  rw [Witness.stateLaw, Measure.sum_apply _ hE.compl]
  trans ∑' _ : ℕ, (0 : ℝ≥0∞)
  · apply tsum_congr
    intro i
    rw [fock_number_shellLaw, Measure.sum_apply _ hE.compl]
    trans ∑' _ : WaveIndex, (0 : ℝ≥0∞)
    · apply tsum_congr
      intro j
      rw [Measure.map_apply measurable_const hE.compl]
      have h : (fun _ : Shell j.1 => (j.1 : ℝ)) ⁻¹' Eᶜ = ∅ := by
        exact Set.preimage_const_of_notMem (show (j.1 : ℝ) ∉ Eᶜ from fun hj => hj ⟨j.1,rfl⟩)
      rw [h, measure_empty]
    · exact tsum_zero
  · exact tsum_zero

private theorem stateLaw_number_finite_of_deficit (F : Fock H ħ) (σ : State H)
    {C : ℝ} (hC : 0 ≤ C)
    (hdef : ∀ t : ℝ, t ^ 2 ≤ 1 →
      1 - (∫ e : ℝ, gaussianWeylRate t ^ max 0 e ∂Witness.stateLaw σ F.number) ≤ C * t ^ 2) :
    (∫⁻ e, ENNReal.ofReal e ∂Witness.stateLaw σ F.number) < ⊤ := by
  let μ := Witness.stateLaw σ F.number
  let t (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  let r (j : ℕ) := gaussianWeylRate (t j)
  let g (j : ℕ) (e : ℝ) := (1 - r j ^ max 0 e) / (1 - r j)
  have ht (j : ℕ) : t j ^ 2 ≤ 1 :=
    pow_le_one₀ (show 0 ≤ t j by dsimp [t]; positivity)
      (show t j ≤ 1 by dsimp [t]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j])
  have hp (j : ℕ) : 0 < r j := gaussianWeylRate_pos (ht j)
  have hL (j : ℕ) : 1 - r j = t j ^ 2 / (1 + t j ^ 2 / 2) := by
    simp only [r, gaussianWeylRate, sub_sub_cancel]
  have hden (j : ℕ) : 0 < 1 - r j := by rw [hL]; dsimp [t]; positivity
  have hr (j : ℕ) (e : ℝ) : 0 ≤ r j ^ max 0 e := Real.rpow_nonneg (hp j).le _
  have hr₁ (j : ℕ) (e : ℝ) : r j ^ max 0 e ≤ 1 :=
    Real.rpow_le_one (hp j).le (gaussianWeylRate_le_one _) (le_max_left _ _)
  have hcont (j : ℕ) : Continuous (fun e : ℝ => r j ^ max 0 e) :=
    (Real.continuous_const_rpow (hp j).ne').comp (continuous_const.max continuous_id)
  have hg (j : ℕ) (e : ℝ) : 0 ≤ g j e := div_nonneg (sub_nonneg.mpr (hr₁ j e)) (hden j).le
  have hInt (j : ℕ) : Integrable (fun e : ℝ => r j ^ max 0 e) μ :=
    (integrable_const (1 : ℝ)).mono' (hcont j).aestronglyMeasurable
      (ae_of_all _ fun e => by rw [Real.norm_of_nonneg (hr j e)]; exact hr₁ j e)
  have hG (j : ℕ) : Integrable (g j) μ := ((integrable_const 1).sub (hInt j)).div_const _
  have hBound (j : ℕ) : (∫⁻ e, ENNReal.ofReal (g j e) ∂μ) ≤ ENNReal.ofReal (2 * C) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hG j) (ae_of_all _ (hg j))]
    apply ENNReal.ofReal_le_ofReal
    change ∫ e, (1 - r j ^ max 0 e) / (1 - r j) ∂μ ≤ _
    rw [integral_div, integral_sub (integrable_const _) (hInt j), integral_const, probReal_univ, smul_eq_mul, one_mul]
    apply (div_le_iff₀ (hden j)).mpr
    apply (hdef (t j) (ht j)).trans
    rw [hL, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 1 + t j ^ 2 / 2)).mpr
    have hh := mul_le_mul_of_nonneg_left (ht j) (show 0 ≤ C * t j ^ 2 by positivity)
    nlinarith only [hh, show 0 ≤ C * t j ^ 2 by positivity]
  have hmeas (j : ℕ) : Measurable (fun e => ENNReal.ofReal (g j e)) :=
    (((continuous_const.sub (hcont j)).div_const _).measurable).ennreal_ofReal
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr1 : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    have hp := (ht0.pow 2).div (tendsto_const_nhds.add ((ht0.pow 2).div_const 2))
      (by norm_num : (1 : ℝ) + 0 ^ 2 / 2 ≠ 0)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    change Tendsto r atTop (𝓝 (1 - 0 ^ 2 / (1 + 0 ^ 2 / 2))) at hsub
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] using hsub
  have hLim : ∀ᵐ e ∂μ, Tendsto (fun j => ENNReal.ofReal (g j e)) atTop (𝓝 (ENNReal.ofReal e)) := by
    filter_upwards [stateLaw_number_ae_nat F σ] with e he
    obtain ⟨k,rfl⟩ := he
    have heq (j : ℕ) : g j (k : ℝ) = ∑ i ∈ Finset.range k, r j ^ i := by
      dsimp only [g]
      rw [max_eq_right (Nat.cast_nonneg k), Real.rpow_natCast, div_eq_iff (hden j).ne', geom_sum_mul_neg]
    simp_rw [heq]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      tendsto_finsetSum (Finset.range k) (fun i _ => hr1.pow i)
  calc
    _ = ∫⁻ e, Filter.liminf (fun j => ENNReal.ofReal (g j e)) atTop ∂μ :=
      lintegral_congr_ae (hLim.mono fun _ he => he.liminf_eq.symm)
    _ ≤ Filter.liminf (fun j => ∫⁻ e, ENNReal.ofReal (g j e) ∂μ) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (2 * C) := liminf_le_of_frequently_le' (Frequently.of_forall hBound)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The exact finite-carrier Gaussian characteristic controls the uncut
first moment of the actual Fock number law of this same normal density. -/
theorem finiteCarrierGaussian_occupation (F : Fock H ħ) (D : Difference p n S)
    (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) :
    (∫⁻ e, ENNReal.ofReal e ∂Measure.sum (fun i => F.number.law (ρ.vec i : H.E))) < ⊤ := by
  obtain ⟨C,hC,hdef⟩ := carrierState_occupation_deficit F D (stdOrthonormalBasis ℂ (carrier D)) ρ hρ
  let σ : State H := ⟨fun i => (ρ.vec i : H.E), ρ.trace_one⟩
  exact stateLaw_number_finite_of_deficit F σ hC hdef

end QG.Scalar.Geometry.PriorGaussian
