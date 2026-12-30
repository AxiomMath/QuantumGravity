import QG.Canonical.Passage
import QG.Scalar.Laboratory.Controls.LabFrameNorm
import QG.Boson.Diagonal
import QG.Scalar.Laboratory.Controls.LabOpeningFlagReads
import QG.Scalar.Laboratory.Controls.LabTerminalColumnComparison

/-! The physical entrance and exit columns after the original frame
read, compression and common signed phase. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open QG.Boson

variable {c : Constants} (x : Realized c)

/-- The order-zero physical price is exactly the squared original Fock
norm, under the original sector Lebesgue measures. -/
theorem labPriceSq_zero (v : x.H.E) : priceSq x 0 v = ENNReal.ofReal (‖v‖ ^ 2) := by
  unfold priceSq
  simp only [Nat.mul_zero, pow_zero, one_mul]
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have h (n : ℕ) :
      (∫⁻ k, ENNReal.ofReal (∑ a, ‖x.F.wave n v k a‖ ^ 2)) =
        ENNReal.ofReal ((sectorMass (S.wave n v)).real Set.univ) := by
    rw [sectorMass_real (S.valid n v) MeasurableSet.univ, setIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal]
    · exact sectorMass_integrable (S.valid n v)
    · exact ae_of_all _ fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [h]
  have hs := ShellObservable.mass_sum S v
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs.summable, hs.tsum_eq]

variable {x}

private theorem frame_inner_toLp {f g : Forty → x.H.E}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ X, ⟪f X, g X⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with X hX hY
  rw [hX, hY]

private theorem toLp_norm_sq {f : Forty → x.H.E} (hf : MemLp f 2 volume) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), frame_inner_toLp hf hf]
  have he (X : Forty) : ⟪f X, f X⟫_ℂ = (‖f X‖ ^ 2 : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  simp only [he, integral_complex_ofReal]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    (ae_of_all _ fun _ => sq_nonneg _)

/-- The original synthesis of two square-integrable position columns
is contractive if the forward frame read is contractive. The integral
cost retains the actual forty-position Lebesgue measure. -/
theorem labHighColumn_diff {j : ℕ} (D : Labels x j)
    (hm : ∀ v, MemLp (D.atFrame v) 2 volume)
    (hb : ∀ v, ‖(hm v).toLp (D.atFrame v)‖ ≤ ‖v‖)
    {u z : Forty → x.H.E} {b b' : x.H.E}
    (hu : ScalarModel.Lab.highColumn D u b) (hz : ScalarModel.Lab.highColumn D z b') :
    ENNReal.ofReal (‖b - b'‖ ^ 2) ≤ ∫⁻ X, ENNReal.ofReal (‖u X - z X‖ ^ 2) := by
  let d := b - b'
  let hf := hu.1.sub hz.1
  have hPair : ⟪d, d⟫_ℂ = ⟪(hm d).toLp (D.atFrame d), hf.toLp (u - z)⟫_ℂ := by
    rw [frame_inner_toLp]
    have hU := (L2.integrable_inner (𝕜 := ℂ) ((hm d).toLp _) (hu.1.toLp _)).congr
      (by filter_upwards [(hm d).coeFn_toLp, hu.1.coeFn_toLp] with X hX hY; rw [hX, hY])
    have hZ := (L2.integrable_inner (𝕜 := ℂ) ((hm d).toLp _) (hz.1.toLp _)).congr
      (by filter_upwards [(hm d).coeFn_toLp, hz.1.coeFn_toLp] with X hX hY; rw [hX, hY])
    change ⟪d, b - b'⟫_ℂ = _
    rw [inner_sub_right, hu.2, hz.2, ← integral_sub hU hZ]
    exact integral_congr_ae (ae_of_all _ fun X => (inner_sub_right _ _ _).symm)
  have hN := (congrArg norm hPair).trans_le (norm_inner_le_norm _ _)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), pow_two] at hN
  have hBound : ‖d‖ ≤ ‖hf.toLp (u - z)‖ := by
    rcases (norm_nonneg d).eq_or_lt with he | hd
    · exact he.ge.trans (norm_nonneg _)
    · exact le_of_mul_le_mul_left (hN.trans
        (mul_le_mul_of_nonneg_right (hb d) (norm_nonneg _))) hd
  change ENNReal.ofReal (‖d‖ ^ 2) ≤ ∫⁻ X, ENNReal.ofReal (‖(u - z) X‖ ^ 2)
  rw [← toLp_norm_sq hf]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hBound _)

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- Apply the signed original phase after the physical frame read.
The squared field error pays the order-zero energy graph error,
the original projection leakage, and the reached packet error. -/
theorem labCostThrough_of_closeColumns (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j)
    {q : ℕ} {a : ℝ} {v b' z : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}
    (hc : Canonical.Timing.costThrough U q a v u) (hz : closeColumns U u z)
    (hIdeal : ∀ i, highColumn U.labels (fun X => packet U.E j X • z i) (b' i)) :
    let φ := cis (-baseMass j * (a + physicalS j))
    (∑' i, ENNReal.ofReal (‖v i - x.J (φ • b' i)‖ ^ 2)) ≤
      3 * (ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) +
        ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) + ENNReal.ofReal (ε ^ 2)) := by
  dsimp only
  let φ := cis (-baseMass j * (a + physicalS j))
  obtain ⟨b, h, _, hLeak, hCost⟩ := hc
  let E₁ (i : ℕ) := ‖x.J.symm (v i) - φ • U.P (b i)‖
  let E₂ (i : ℕ) := ‖U.P (b i) - b i‖
  let E₃ (i : ℕ) := ‖b i - b' i‖
  have h₁ : (∑' i, ENNReal.ofReal (E₁ i ^ 2)) ≤ ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) := by
    simpa only [labPriceSq_zero, E₁, φ] using hCost (m := 0) (Nat.zero_le q)
  have h₂ : (∑' i, ENNReal.ofReal (E₂ i ^ 2)) ≤ ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) := hLeak
  have h₃ : (∑' i, ENNReal.ofReal (E₃ i ^ 2)) ≤ ENNReal.ofReal (ε ^ 2) :=
    (ENNReal.tsum_le_tsum fun i => labHighColumn_diff U.labels
      (fun v => (labels_atFrame_l2_le U.labels v hj).1)
      (fun v => labels_atFrame_toLp_norm_le U.labels v hj _) (h i) (hIdeal i)).trans hz.2
  have hφ : ‖φ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hPoint (i : ℕ) :
      ‖v i - x.J (φ • b' i)‖ ≤ E₁ i + E₂ i + E₃ i := by
    have he : v i - x.J (φ • b' i) = x.J
        ((x.J.symm (v i) - φ • U.P (b i)) + φ • (U.P (b i) - b i) + φ • (b i - b' i)) := by
      apply x.J.symm.injective
      simp only [map_sub, LinearIsometryEquiv.symm_apply_apply, smul_sub]
      abel
    rw [he, LinearIsometryEquiv.norm_map]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simpa only [norm_smul, hφ, one_mul, E₁, E₂] using
        norm_add_le (x.J.symm (v i) - φ • U.P (b i)) (φ • (U.P (b i) - b i))
    · simp only [norm_smul, hφ, one_mul, E₃, le_refl]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (3 * (E₁ i ^ 2 + E₂ i ^ 2 + E₃ i ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      apply (pow_le_pow_left₀ (norm_nonneg _) (hPoint i) 2).trans
      nlinarith only [sq_nonneg (E₁ i - E₂ i), sq_nonneg (E₁ i - E₃ i), sq_nonneg (E₂ i - E₃ i)]
    _ = 3 * ((∑' i, ENNReal.ofReal (E₁ i ^ 2)) +
        (∑' i, ENNReal.ofReal (E₂ i ^ 2)) + (∑' i, ENNReal.ofReal (E₃ i ^ 2))) := by
      have hAdd (i : ℕ) : ENNReal.ofReal (E₁ i ^ 2 + E₂ i ^ 2 + E₃ i ^ 2) =
          ENNReal.ofReal (E₁ i ^ 2) + ENNReal.ofReal (E₂ i ^ 2) + ENNReal.ofReal (E₃ i ^ 2) := by
        rw [ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), hAdd,
        ENNReal.ofReal_ofNat, ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by gcongr


variable [Fintype ι] {L : Pilot ι} {D : Dials A L} {o : Opening A}
  {q n : ℕ} {t a : ℝ} {tag : ℤ} {y : Means ι}
  {g : List (Step ι)} {dates : List (ℝ × ℝ)}

/-- On the original reached opening presentation, the operated
comparison and the followed clock trajectory give a joint column
bound at every admissible date. The comparison supply uses the
synthesized low profile and the same physical carrier phase. -/
theorem labOperated_datedColumns (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j)
    {C : Canonical.Timing.Circle U.D (physicalS j) ε y g dates} (P : Canonical.Timing.Trajectory C)
    (s : Program) (ρ τ σ : State x.H) (E : Compared U.D o D n (physicalS j) tag t)
    (ha : a ∈ Set.Icc t (terminal s (physicalS j) n .second + window (physicalS j) n))
    (hStock : ∀ i, o.supply.stock.vec i = bareColumn ρ j t i)
    (hOp : Canonical.Timing.operated U q
      (terminal s (physicalS j) n .second + window (physicalS j) n) ρ τ E)
    (hFollow : follows U P s τ σ E) (Z : Supply Lab.Letter x.H o.joint)
    (b : Lab.Letter → Flag → ℕ → x.H.E)
    (hSynthesis : ∀ l f i,
      highColumn U.labels (fun X => packet U.E j X • liftPacket U.modes C (.inl s) a (fun θ =>
        P.U θ a ((P.U θ t).symm (E.row l f (P.U θ t (pilotShift A y (σ.vec i))))))) (b l f i))
    (hIdeal : ∀ l i, Z.enter l (Z.stock.vec i) = ∑ f : Flag,
      o.split.pair (x.J (cis (-baseMass j * (a + physicalS j)) • b l f i)) (ket f))
    (V : Iso o.joint o.joint)
    (hV : ∀ u f, V (o.split.pair u f) = o.split.pair (x.wait (c.length * (a-t)) u) f)
    (l : Lab.Letter) :
    (∑' i, ENNReal.ofReal (‖V (o.supply.enter l (o.supply.stock.vec i)) -
      Z.enter l (Z.stock.vec i)‖ ^ 2)) ≤
      (Fintype.card Flag : ℝ≥0∞) * (3 * (ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) +
        ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) + ENNReal.ofReal (ε ^ 2))) := by
  let v (i : ℕ) (f : Flag) := x.wait (c.length * (a-t)) (branch o l f (bareColumn ρ j t i))
  let z (i : ℕ) (f : Flag) := x.J (cis (-baseMass j * (a + physicalS j)) • b l f i)
  let e (i : ℕ) (f : Flag) := ENNReal.ofReal (‖v i f - z i f‖ ^ 2)
  have he (i : ℕ) :
      ENNReal.ofReal (‖V (o.supply.enter l (o.supply.stock.vec i)) -
        Z.enter l (Z.stock.vec i)‖ ^ 2) = ∑ f, e i f := by
    rw [labOpening_enter_sum, map_sum, hIdeal]
    simp only [hStock, hV]
    change ENNReal.ofReal (‖(∑ f, o.split.pair (v i f) (ket f)) -
      ∑ f, o.split.pair (z i f) (ket f)‖ ^ 2) = _
    rw [labFlaggedVector_error_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [he]
  have hComm : (∑' i, ∑ f, e i f) = ∑ f, ∑' i, e i f := calc
    _ = ∑' i, ∑' f, e i f := tsum_congr fun i => (tsum_fintype _).symm
    _ = ∑' f, ∑' i, e i f := ENNReal.tsum_comm
    _ = _ := tsum_fintype _
  rw [hComm]
  have hBound (f : Flag) : (∑' i, e i f) ≤
      3 * (ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) +
        ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) + ENNReal.ofReal (ε ^ 2)) :=
    labCostThrough_of_closeColumns U hj (hOp l f a ha).1 (hFollow.2 l f a ha) (hSynthesis l f)
  exact (Finset.sum_le_sum fun f _ => hBound f).trans_eq (by simp [nsmul_eq_mul])

end QG.Scalar.Laboratory
