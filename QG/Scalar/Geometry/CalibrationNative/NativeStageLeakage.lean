import QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
import QG.Scalar.Geometry.CalibrationNative.NativeCountJets
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Positive-order cutoff leakage on the calibrated native annular test plane. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Geometry.NativeStageLeakage
open ScalarModel ScalarModel.BH Boson
open QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeCoherentPlane NativeCountJets

private def toAmpMap (c : Constants) : Amp →ₗ[ℝ] Amp where
  toFun := toAmp c
  map_add' f g := by
    funext k
    exact smul_add _ _ _
  map_smul' a f := by
    funext k
    change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • (a • f k) =
      a • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • f k)
    rw [smul_smul, smul_smul, mul_comm]

private def dilateMap (L : ℝ) : Amp →ₗ[ℝ] Amp where
  toFun := dilate L
  map_add' f g := by
    funext k i
    exact mul_add _ _ _
  map_smul' a f := by
    funext k i
    change ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (a • f (L • k) i) =
      a • (((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f (L • k) i)
    rw [Complex.real_smul, Complex.real_smul, mul_left_comm]

private def stageAmp (c : Constants) (R : ℝ) (j : ℕ) : Amp →ₗ[ℝ] Amp :=
  r j • (dilateMap (length c (r j))).comp
    ((R / r j) • (dilateMap (R / r j)).comp (toAmpMap units))

private theorem stageAmp_apply (c : Constants) (R : ℝ) (j : ℕ) (z : Amp) :
    stageAmp c R j z = r j • dilate (length c (r j)) (native R j z) := rfl

private theorem stage_col_eq {c : Constants} (x : Realized c) (R : ℝ) (j : ℕ)
    {n : ℕ} (y : Amp) (v : Fin n → Amp) :
    (fun p : Fin n → ℝ =>
      nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))) =
      column x.F (stageAmp c R j y) (fun i => stageAmp c R j (toEnergy units (v i))) := by
  funext p
  unfold nativeVector column
  rw [← stageAmp_apply, map_add, map_sum]
  simp_rw [map_smul]

private theorem r_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem stageAmp_valid (c : Constants) {R : ℝ} (hR : 0 < R) (j : ℕ)
    {z : Amp} (hz : Amplitude (toAmp units z)) : Amplitude (stageAmp c R j z) := by
  rw [stageAmp_apply]
  change Amplitude (((r j : ℝ) : ℂ) • dilate (length c (r j))
    (((R / r j : ℝ) : ℂ) • dilate (R / r j) (toAmp units z)))
  exact amplitude_smul _ (dilate_valid (mul_pos (r_pos j)
    (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)))
    (amplitude_smul _ (dilate_valid (div_pos hR (r_pos j)) hz)))

private theorem normAmp_smul_real {u : Amp} (hu : Amplitude u) {a : ℝ} (ha : 0 ≤ a) :
    normAmp (a • u) = a * normAmp u := by
  change normAmp ((a : ℂ) • u) = _
  rw [← ampLp_norm (amplitude_smul _ hu), ampLp_smul _ hu, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ha, ampLp_norm hu]

private theorem normAmp_dilate {L : ℝ} (hL : 0 < L) (u : Amp) :
    normAmp (dilate L u) = normAmp u := by simp only [normAmp, dilate_pair hL]

set_option maxHeartbeats 1000000 in
private theorem stageAmp_norm (c : Constants) {R : ℝ} (hR : 0 < R) (j : ℕ)
    {z : Amp} (hz : Amplitude (toAmp units z)) :
    normAmp (stageAmp c R j z) = R * normAmp (toAmp units z) := by
  have hr := r_pos j
  have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hδ := div_pos hR hr
  have hz' : Amplitude (native R j z) :=
    amplitude_smul ((R / r j : ℝ) : ℂ) (dilate_valid hδ hz)
  rw [stageAmp_apply, normAmp_smul_real (dilate_valid hL hz') hr.le, normAmp_dilate hL,
    native, normAmp_smul_real (dilate_valid hδ hz) hδ.le, normAmp_dilate hδ, ← mul_assoc]
  congr 1
  field_simp

private theorem toAmp_toEnergy_valid {v : Amp} (hv : Amplitude v) :
    Amplitude (toAmp units (toEnergy units v)) := by
  have he := (QG.Scalar.Fields.toAmp_toEnergy units v).symm
  refine ⟨fun i => (memLp_congr_ae (he.fun_comp fun a => a i)).mp (hv.1 i), ?_⟩
  filter_upwards [hv.2, he] with k hk eq
  exact eq ▸ hk

private theorem stage_dirPrice {c : Constants} {R : ℝ} (hR : 0 < R) (j : ℕ)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) :
    dirPrice (fun i => stageAmp c R j (toEnergy units (v i))) = R * dirPrice v := by
  rw [dirPrice, dirPrice, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := toAmp_toEnergy_valid (hv i)
  rw [stageAmp_norm c hR j hi, ← ampLp_norm hi, ← ampLp_norm (hv i),
    ampLp_congr hi (hv i) (QG.Scalar.Fields.toAmp_toEnergy units (v i))]

def jetPrice (k : ℕ) (r D : ℝ) : ℝ :=
  Real.exp 1 * (8 * ((k : ℝ) + 1) * (1 + 4 * D) * r ^ 3) ^ k

private theorem active_stage_jets {H : Hilbert} {h : ℝ} (F : Fock H h) (b : Plateau)
    {R η : ℝ} {j n : ℕ} (ha : active R j) (hη : 0 < η)
    {f : Amp} {a : Fin n → Amp} (hf : Amplitude f) (hA : ∀ i, Amplitude (a i))
    (hMean : normAmp f ^ 2 ≤ (r j)^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    {D : ℝ} (hD : 0 ≤ D) (hD' : dirPrice a ≤ R * D) (k : ℕ) :
    let u := column F f a
    let T := b.window F.number j ((r j) ^ 2)
    ‖iteratedFDeriv ℝ k u 0‖ ≤ jetPrice k (r j) D ∧
    ‖iteratedFDeriv ℝ k (fun p => T (u p) - u p) 0‖ ≤
      jetPrice k (r j) D * Real.exp (-(R / 128)) := by
  let B := normAmp f
  let P := dirPrice a
  let t := r j
  let ρ := (4 * (1 + B) * (1 + P))⁻¹
  let s := P * ρ
  have ht : 0 < t := r_pos j
  have ht1 : 1 ≤ t := by
    change (1 : ℝ) ≤ 2 ^ j
    exact one_le_pow₀ (by norm_num)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hs : 0 ≤ s := mul_nonneg hP hρ.le
  have hηe : η ≤ b.edge j := by
    by_contra! hc
    exact (not_lt_of_ge ((sq_nonneg B).trans hMean)) (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hc))
  have hsBounds : 4 * (1 + B) * s ≤ 1 := by
    dsimp only [s, ρ]
    rw [← mul_assoc]
    have hEq : 4 * (1 + B) * P * (4 * (1 + B) * (1 + P))⁻¹ = P / (1 + P) := by
      field_simp
    rw [hEq]
    exact (div_le_one₀ (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
  have hs1 : s ≤ 1 := by nlinarith [mul_nonneg hB hs]
  have hGap : 1 ≤ t ^ 2 * η := by
    have hηt : 1 ≤ t * η := (le_of_mul_le_mul_right
      (show 1 * η ≤ (t * η) * η by nlinarith [hηe.trans hMargin]) hη)
    nlinarith [mul_le_mul_of_nonneg_left hηt ht.le]
  have hMean' : (B + s) ^ 2 ≤ t ^ 2 * (b.edge j - η / 2) := by
    have hs' := mul_le_mul_of_nonneg_right hs1 hs
    nlinarith [show B ^ 2 ≤ t ^ 2 * (b.edge j - η) from hMean]
  have hCorr : s * (B + s) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs1 hs]
  have hJets := plane_jets_le F b j hf hA ht (half_pos hη) hρ hMean' hCorr k
  have hB2 : B ≤ t ^ 2 := by
    apply (sq_le_sq₀ hB (by positivity)).mp
    calc
      _ ≤ t ^ 2 * (b.edge j - η) := hMean
      _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left
        ((sub_le_self _ hη.le).trans he) (sq_nonneg t)
      _ ≤ (t ^ 2) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)]
  have hP1 : P ≤ 4 * t * D :=
    hD'.trans (mul_le_mul_of_nonneg_right (by linarith [ha.1] : R ≤ 4 * t) hD)
  have hρinv : ρ⁻¹ ≤ 8 * (1 + 4 * D) * t ^ 3 := by
    have hb : 1 + B ≤ 2 * t ^ 2 := by nlinarith
    have hp : 1 + P ≤ (1 + 4 * D) * t := by nlinarith
    dsimp only [ρ]
    rw [inv_inv]
    calc
      _ ≤ 4 * (2 * t ^ 2) * ((1 + 4 * D) * t) := by gcongr
      _ = _ := by ring
  have hPrice : Real.exp 1 / (ρ / ((k : ℝ) + 1)) ^ k ≤ jetPrice k t D := by
    rw [jetPrice, div_eq_mul_inv, ← inv_pow, inv_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hρinv (by positivity : 0 ≤ (k : ℝ) + 1)).trans_eq (by ring)
  have hExp : Real.exp (-(t ^ 2 * (η / 2) ^ 2 / (8 * b.edge j))) ≤ Real.exp (-(R / 128)) := by
    apply Real.exp_le_exp.mpr
    have hBound : t / 32 ≤ t ^ 2 * (η / 2) ^ 2 / (8 * b.edge j) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) (b.smooth j).1)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hMargin ht.le]
    linarith [ha.1]
  exact ⟨hJets.1.trans hPrice, hJets.2.trans
    (mul_le_mul hPrice hExp (Real.exp_nonneg _) (by unfold jetPrice; positivity))⟩

/-- For the actual native displacement, the fixed plane directions cost
exactly the physical scale times their original one-particle L² norms.
On the active stages with the stated margin the outer cutoff vector
derivatives therefore have an explicit polynomial times exponential bound. -/
theorem native_stage_jets {c : Constants} (x : Realized c) (b : Plateau)
    {R η : ℝ} {j n : ℕ} (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y))
    (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j) (k : ℕ) :
    let u := fun p : Fin n → ℝ =>
      nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
    let T := b.window x.F.number j ((r j)^2)
    ContDiff ℝ k u ∧
    ‖iteratedFDeriv ℝ k u 0‖ ≤ jetPrice k (r j) (dirPrice v) ∧
    ‖iteratedFDeriv ℝ k (fun p => T (u p) - u p) 0‖ ≤
      jetPrice k (r j) (dirPrice v) * Real.exp (-(R / 128)) := by
  have hR0 : 0 < R := by linarith [ha.2, r_pos j]
  have hf := stageAmp_valid c hR0 j hy
  have hA i := stageAmp_valid c hR0 j (toAmp_toEnergy_valid (hv i).1)
  have hEq : nativeVector (x := x) j (native R j y) = x.F.D (stageAmp c R j y) x.F.o := rfl
  rw [hEq, coherent_mean_eq x.F hf] at hMean
  have hD : 0 ≤ dirPrice v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hd' := (stage_dirPrice (c := c) hR0 j (fun i => (hv i).1)).le
  let u := fun p : Fin n → ℝ =>
    nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
  let T := b.window x.F.number j ((r j)^2)
  change ContDiff ℝ k u ∧ ‖iteratedFDeriv ℝ k u 0‖ ≤ _ ∧
    ‖iteratedFDeriv ℝ k (fun p => T (u p) - u p) 0‖ ≤ _
  rw [show u = _ from stage_col_eq x R j y v]
  exact ⟨contDiff_column x.F hf hA k,
    active_stage_jets x.F b ha hη hf hA hMean hMargin he hD hd' k⟩

/-- The native read of the installed sandwich differs from the uncut
middle's diagonal by a rapid derivative error when the middle norm has
polynomial cost. The common middle operator is an explicit input. -/
theorem native_count_sandwich_jets {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} (d : Canonical.BH.HighClock x f J) {R η : ℝ} {j n : ℕ} (ha : active R j)
    (hη : 0 < η) {y : Amp} {v : Fin n → Amp}
    (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (d.data.windows.counts.edge j - η))
    (hMargin : d.data.windows.counts.edge j ≤ r j * η^2)
    (he : d.data.windows.counts.edge j ≤ r j)
    {M : Op x.H} (hZ : let T := d.data.windows.counts.window x.F.number j ((r j)^2)
      d.data.windows.Z j = T * M * T) (k : ℕ) :
    let z := fun p : Fin n → ℝ => native R j (y + ∑ i, p i • toEnergy units (v i))
    let u := fun p => nativeVector (x := x) j (z p)
    let A := fun i => jetPrice i (r j) (dirPrice v)
    ‖iteratedFDeriv ℝ k
      (fun p => QG.Canonical.BH.nativeRead d j true (z p) - (ev (u p) M).re) 0‖ ≤
      2 * ‖M‖ * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * A (k - i))) *
        Real.exp (-(R / 128)) := by
  let b := d.data.windows.counts
  let T := b.window x.F.number j ((r j)^2)
  let u := fun p : Fin n → ℝ =>
    nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
  let A := fun i => jetPrice i (r j) (dirPrice v)
  let e := Real.exp (-(R / 128))
  have hJets (i : ℕ) := native_stage_jets x b ha hη hy hv hMean hMargin he i
  have hWindow := Fields.plateauWindow_spec b x.F.number j ((r j)^2)
  have hA : ∀ i ≤ k, ‖iteratedFDeriv ℝ i u 0‖ ≤ A i := fun i _ => (hJets i).2.1
  have hL : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun p => T (u p) - u p) 0‖ ≤ A i * e :=
    fun i _ => (hJets i).2.2
  have hResult := real_sandwich_iteratedFDeriv_le hZ hWindow.1 hWindow.2.2.1
    (hJets k).1 0 hA hL
  refine hResult.trans_eq ?_
  have h (i : ℕ) : (k.choose i : ℝ) *
      (A i * (A (k - i) * e) + A i * e * A (k - i)) =
      (k.choose i : ℝ) * (A i * A (k - i)) * (2 * e) := by ring
  simp_rw [h, ← Finset.sum_mul]
  ring

/-- The linear upper edge bound used for the polynomial price follows
uniformly on the active stages from the installed taper's subpower edge. -/
theorem active_edge_eventually (b : Plateau) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → b.edge j ≤ r j := by
  have hStage : ∀ᶠ j in atTop, b.edge j ≤ r j := by
    filter_upwards [b.slow 1 zero_lt_one] with j hj
    exact (le_abs_self _).trans (by simpa only [zero_add, Real.rpow_one] using hj)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hStage
  filter_upwards [eventually_ge_atTop (4 * r N)] with R hR j ha
  apply hN j
  by_contra! h
  have hLess : r j < r N := by
    unfold r
    exact pow_lt_pow_right₀ (by norm_num) h
  linarith [ha.1]

end QG.Scalar.Geometry.NativeStageLeakage
