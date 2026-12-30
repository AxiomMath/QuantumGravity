import QG.Scalar.Laboratory.Paths.PathExistingBlankCutNumber
import QG.Scalar.Laboratory.Resets.PathResetCosts
import QG.Scalar.Laboratory.Paths.PathLoadAdditive
import QG.Scalar.Laboratory.Paths.ComovingPhysicalMean
import QG.Canonical.CarrierLabels
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCauchyWeighted

/-! The actual partial path loads and the endpoint encoding charge. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Witness
open QG.Canonical
open private scaling_displacement from QG.Scalar.Laboratory.Paths.PathGaugeSplit
open private pathCap_scaling from QG.Scalar.Laboratory.Paths.PathLoadedNumberCap
open private pathColumn_read_eq from QG.Scalar.Laboratory.Paths.PathFractionalCut
open private splitLeft_mul from QG.Scalar.Laboratory.Resets.PathResetReads
open private ampLp_weight_control from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCauchyWeighted
open private freeComovingMean mean_le_div_of_scaled from QG.Scalar.Laboratory.Paths.ComovingPhysicalMean

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

/-- Density version of the additive half-order displacement inequality, with
a finite upper bound on the initial half-energy or half-number norm. -/
def PathHalfMeanShift (S : Sectors x.H) (Q : Spectrum x.H) (size : Label → ℝ) : Prop :=
  ∀ (ρ : State x.H) (z : Label) (b : ℝ), 0 ≤ b → ρ.mean Q ≤ ENNReal.ofReal (b ^ 2) →
    (inFrame (S.displacement (amplitude c.hbar z)) ρ).mean Q ≤ ENNReal.ofReal ((b + size z) ^ 2)

private def prefixLabel (l : Layout) (r L : ℝ) (h : Path → Test) (i : Path)
    (t : Bool → ℝ) (e : ℝ) : Label :=
  L • (t false • legLoad l r (false,i.1) + t true • legLoad l r (true,i.2)) +
    e • momentumPulse (h i)

private theorem prefixLabel_commuting (h : Path → Test) (i : Path)
    (t : Bool → ℝ) (e : ℝ) :
    commutingShift (prefixLabel l r L h i t e) = 0 := by
  have hEq : prefixLabel l r L h i t e = momentumPulse
      (L • (t false • (r • l.f (false,i.1)) + t true • (r • l.f (true,i.2))) + e • h i) := by
    simp [prefixLabel, legLoad, momentumPulse]
  rw [hEq]
  funext k a
  have hcoe : (⇑(0 : Test)) = (0 : Space3 → ℝ) := by
    funext y
    simp
  have hzero : transform (0 : Space3 → ℝ) k = 0 := by
    rw [← hcoe, ← Labels.transformSchwartz_apply, map_zero, zero_apply]
  rcases a with ij | u
  · simp [momentumPulse, commutingShift, sc, fourierSlice, hzero]
  · cases u
    simp [momentumPulse, commutingShift, sc, fourierSlice, hzero]

private theorem prefixLabel_endpoint (i : Path) :
    prefixLabel l r L 0 i 1 0 = L • jointLoad l r i := by
  simp only [prefixLabel, Pi.one_apply, one_smul, zero_smul, add_zero, jointLoad, legLoad,
    ← smul_add, momentumPulse]
  simp

private def prefixChart (x : Realized c) (L : ℝ) : Unitary x.H x.H :=
  (x.F.scaling L).trans x.J

private theorem prefixChart_apply (S : Sectors x.H) (hs : x.F = S.fock c.hbar)
    (A : Shear c) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    (hL : 0 < L) (z : Label) (hz : commutingShift z = 0) (v : x.H.E) :
    w.W (dilate L (amplitude c.hbar z)) (prefixChart x L v) =
      prefixChart x L (S.displacement (amplitude c.hbar z) v) := by
  have hs' : x.F.scaling L = S.scaling L := by rw [hs]; rfl
  have he := Fields.sharpReturn_firstKick_eq_ordinary A S b hBoundary w z hz hL L⁻¹ (S.scaling L v)
  rw [mul_inv_cancel₀ hL.ne', one_smul] at he
  simpa only [prefixChart, LinearIsometryEquiv.trans_apply, hs',
    scaling_displacement S hL (amplitude_valid c.quantum z)] using he

private theorem prefixDensity_eq {ρ σ : State x.H} (h : ρ.vec = σ.vec) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

private theorem prefixCutState (S : Sectors x.H) (hs : x.F = S.fock c.hbar)
    (A : Shear c) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    (hL : 0 < L) (z : Label) (hz : commutingShift z = 0) (σ : State x.H) :
    inFrame (prefixChart x L).symm (inFrame (w.W (dilate L (amplitude c.hbar z))) σ) =
      inFrame (S.displacement (amplitude c.hbar z)) (inFrame (prefixChart x L).symm σ) := by
  have h (n : ℕ) := prefixChart_apply (w := w) S hs A b hBoundary hL z hz
    ((prefixChart x L).symm (σ.vec n))
  simp only [LinearIsometryEquiv.apply_symm_apply] at h
  apply prefixDensity_eq
  funext n
  change (prefixChart x L).symm (w.W (dilate L (amplitude c.hbar z)) (σ.vec n)) = _
  rw [h, LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem prefixNumberMean_eq (hL : 0 < L) (ρ : State x.H) :
    (inFrame (prefixChart x L).symm ρ).mean x.F.number =
      (inFrame x.J.symm ρ).mean x.F.number := by
  apply iSup_congr
  intro k
  change ENNReal.ofReal (((inFrame (x.F.scaling L).symm (inFrame x.J.symm ρ)).read
    (x.F.number.bounded (cost (k : ℝ)))).re) = _
  rw [pushed (x.F.scaling L).symm (inFrame x.J.symm ρ) _, pathCap_scaling x.F hL k.2.le]
  rfl

private theorem prefixReduced {s : Canonical.Paths.Stored w R L} {σ : State x.H}
    (hσ : Reduced s.J.left.pull s.blank σ) (U : Unitary x.H x.H) :
    Reduced (s.J.left.pull ∘ pullOp U) s.blank (inFrame U σ) := by
  intro T
  exact (pushed U σ T).trans (hσ (pullOp U T))

private theorem prefixCappedRead {A : Spectrum x.H} {ρ : State x.H} {B k : ℝ}
    (hk : 0 < k) (h : MeanBound ρ A B) : (ρ.read (A.bounded (cost k))).re ≤ B :=
  (ENNReal.ofReal_le_ofReal_iff h.2).mp
    ((le_iSup (fun k : {q : ℝ // 0 < q} => ENNReal.ofReal (ρ.read (A.bounded (cost k))).re)
      ⟨k, hk⟩).trans h.1)

private theorem prefixEndpoint_read (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (i : Path) (T : Op x.H) :
    let U := s.J.left.pull (unitaryOp (load w l r L 0 i))
    (∑ a : Path, let M := Canonical.Paths.encoding s 1 i a
      (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) =
      (s.blank.read (U.adjoint * s.J.left.pull T * U)).re := by
  intro U
  rw [Finset.sum_eq_single ((0,0) : Path)]
  · simpa only [norm_one, one_pow, one_mul] using
      pathColumn_read_eq s.blank (s.J.left.pull T) (Canonical.Paths.encoding s 1 i (0,0)) U 1
        (fun n => by simpa [U] using pathEncoding_endpoint s hL i (0,0) n)
  · intro a _ ha
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
      pathColumn_read_eq s.blank (s.J.left.pull T) (Canonical.Paths.encoding s 1 i a) U 0
        (fun n => by simpa only [ite_eq_right ha, zero_smul] using pathEncoding_endpoint s hL i a n)
  · simp

private theorem prefixLoadedRead (s : Canonical.Paths.Stored w R L) {σ : State x.H}
    (hσ : Reduced s.J.left.pull s.blank σ) (i : Path) (T : Op x.H) :
    let U := s.J.left.pull (unitaryOp (load w l r L 0 i))
    s.blank.read (U.adjoint * s.J.left.pull T * U) = (inFrame (load w l r L 0 i) σ).read T := by
  intro U
  let V := load w l r L 0 i
  change s.blank.read ((s.J.left.pull (unitaryOp V)).adjoint * s.J.left.pull T *
      s.J.left.pull (unitaryOp V)) = (inFrame V σ).read T
  rw [← pullAdjoint s.J.left.toOperation, ← splitLeft_mul, ← splitLeft_mul,
    show (unitaryOp V).adjoint = unitaryOp V.symm from V.adjoint_eq_symm]
  exact (prefixReduced hσ V T).symm

private theorem prefixLoadedNumber (s : Canonical.Paths.Stored w R L) (hL : 8 < L) {σ : State x.H}
    (hσ : Reduced s.J.left.pull s.blank σ) {B : ℝ} (i : Path)
    (caps : ∀ k > (0 : ℝ),
      let T := pullOp x.J.symm (x.F.number.bounded (cost k))
      (∑ a : Path, let M := Canonical.Paths.encoding s 1 i a
        (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) ≤ B * L ^ 2) :
    (inFrame (prefixChart x L).symm (inFrame (load w l r L 0 i) σ)).mean x.F.number ≤
      ENNReal.ofReal (B * L ^ 2) := by
  rw [prefixNumberMean_eq (by linarith : 0 < L)]
  apply iSup_le
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [pushed x.J.symm _ _, ← prefixLoadedRead s hσ, ← prefixEndpoint_read s hL]
  exact caps k k.2


private def prefixWeight (c : Constants) (z : Label) : ℝ :=
  max 1 (Real.sqrt c.hbar) * ‖ampLp (weightAmp (labelWeight 1) (amplitude c.hbar z))‖

private theorem prefixWeight_nonneg (c : Constants) (z : Label) : 0 ≤ prefixWeight c z := by
  unfold prefixWeight
  positivity

private theorem prefixWeight_add (c : Constants) (z v : Label) :
    prefixWeight c (z + v) ≤ prefixWeight c z + prefixWeight c v := by
  have ha : weightAmp (labelWeight 1) (amplitude c.hbar (z + v)) =
      weightAmp (labelWeight 1) (amplitude c.hbar z) +
        weightAmp (labelWeight 1) (amplitude c.hbar v) := by
    rw [amplitude_add_label]
    funext k
    exact smul_add _ _ _
  unfold prefixWeight
  rw [ha, ampLp_add (weighted_amplitude_valid 1 c.quantum z)
    (weighted_amplitude_valid 1 c.quantum v), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

private theorem prefixWeight_smul (c : Constants) (a : ℝ) (z : Label) :
    prefixWeight c (a • z) = |a| * prefixWeight c z := by
  have ha : weightAmp (labelWeight 1) (amplitude c.hbar (a • z)) =
      (a : ℂ) • weightAmp (labelWeight 1) (amplitude c.hbar z) := by
    rw [amplitude_smul_label]
    funext k j
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  unfold prefixWeight
  rw [ha, ampLp_smul _ (weighted_amplitude_valid 1 c.quantum z), norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  ring

private theorem prefixWeight_sizes (c : Constants) (z : Label) :
    normAmp (energyData c z) ≤ prefixWeight c z ∧
      normAmp (amplitude c.hbar z) ≤ prefixWeight c z := by
  let C := max 1 (Real.sqrt c.hbar)
  let f := amplitude c.hbar z
  let v (k : Space3) := C * labelWeight 1 k
  have hw (k : Space3) : 1 + ‖k‖ ≤ labelWeight 1 k := by
    unfold labelWeight
    rw [pow_one]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hvEq : weightAmp v f = (C : ℂ) • weightAmp (labelWeight 1) f := by
    funext k j
    simp only [v, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  have hf := amplitude_valid c.quantum z
  have hW := weighted_amplitude_valid 1 c.quantum z
  have hv : Amplitude (weightAmp v f) := hvEq ▸ amplitude_smul (C : ℂ) hW
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hvNorm : ‖ampLp (weightAmp v f)‖ = prefixWeight c z := by
    rw [hvEq, ampLp_smul _ hW, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    rfl
  have hNV (k : Space3) : |(1 : ℝ)| ≤ |v k| := by
    have hvk : 0 ≤ v k := mul_nonneg hC ((by positivity : 0 ≤ 1 + ‖k‖).trans (hw k))
    rw [abs_one, abs_of_nonneg hvk]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ((le_add_of_nonneg_right (norm_nonneg k)).trans (hw k))
  have hEV (k : Space3) : |Real.sqrt (c.hbar * ‖k‖)| ≤ |v k| := by
    have hroot : √‖k‖ ≤ 1 + ‖k‖ := by
      nlinarith only [Real.sq_sqrt (norm_nonneg k), sq_nonneg (√‖k‖ - 1)]
    have hvk : 0 ≤ v k := mul_nonneg hC ((by positivity : 0 ≤ 1 + ‖k‖).trans (hw k))
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hvk, Real.sqrt_mul c.quantum.le]
    exact mul_le_mul (le_max_right _ _) (hroot.trans (hw k)) (Real.sqrt_nonneg _) hC
  obtain ⟨hE, hboundE⟩ := ampLp_weight_control (f := f)
    (w := fun k => Real.sqrt (c.hbar * ‖k‖)) (by fun_prop) hf hv hEV
  have hOne : weightAmp (fun _ => (1 : ℝ)) f = f := by
    funext k j
    simp [weightAmp]
  have hboundN := (ampLp_weight_control (f := f) (w := fun _ => (1 : ℝ))
    measurable_const hf hv hNV).2
  have hEq : energyData c z = weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) f := rfl
  rw [hOne, ampLp_norm hf, hvNorm] at hboundN
  rw [ampLp_norm hE, hvNorm] at hboundE
  exact ⟨hEq.symm ▸ hboundE, hboundN⟩

private theorem prefixWeight_continuous (c : Constants) : Continuous (prefixWeight c) :=
  continuous_const.mul (weighted_amplitude_continuous 1 c.quantum).norm

private theorem prefixWeight_zero (c : Constants) : prefixWeight c 0 = 0 := by
  have hz : weightAmp (labelWeight 1) 0 = 0 := by
    funext k j
    simp [weightAmp]
  simp [prefixWeight, amplitude_zero_label, hz]

private theorem prefixWeight_bound {sizes : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ}
    (cls : ErrorClass sizes h b) :
    ∃ D > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ (i : Path) (t : Bool → ℝ), fractions t → ∀ e ∈ Set.Icc (0 : ℝ) 1,
        prefixWeight c (prefixLabel l r (sizes n) (h n) i t e) ≤ D * sizes n := by
  let B : ℝ := ∑ j : Paths.Slot, prefixWeight c (legLoad l r j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => prefixWeight_nonneg c _
  have hslot (j : Paths.Slot) : prefixWeight c (legLoad l r j) ≤ B :=
    Finset.single_le_sum (fun k _ => prefixWeight_nonneg c (legLoad l r k)) (Finset.mem_univ j)
  have hlim (i : Path) : Tendsto (fun n => prefixWeight c (momentumPulse (h n i))) atTop (𝓝 0) := by
    have hp : Continuous (momentumPulse : Test → Label) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hz : momentumPulse (0 : Test) = 0 := rfl
    simpa only [Function.comp_def, hz, prefixWeight_zero] using
      (((prefixWeight_continuous c).comp hp).tendsto 0).comp (cls.2.2.2 i)
  refine ⟨2 * B + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun i => (hlim i).eventually_lt_const zero_lt_one,
    cls.1.eventually_ge_atTop (1 : ℝ)] with n hn hL
  intro i t ht e he
  have hL₀ : 0 ≤ sizes n := zero_le_one.trans hL
  have hfrac (s : Bool) (j : Paths.Slot) : prefixWeight c (t s • legLoad l r j) ≤ B := by
    rw [prefixWeight_smul, abs_of_nonneg (ht s).1]
    exact (mul_le_of_le_one_left (prefixWeight_nonneg c _) (ht s).2).trans (hslot j)
  have hshift : prefixWeight c (e • momentumPulse (h n i)) ≤ 1 := by
    rw [prefixWeight_smul, abs_of_nonneg he.1]
    exact (mul_le_of_le_one_left (prefixWeight_nonneg c _) he.2).trans (hn i).le
  apply (prefixWeight_add c _ _).trans
  rw [prefixWeight_smul, abs_of_nonneg hL₀]
  have hlegs := (prefixWeight_add c _ _).trans
    (add_le_add (hfrac false (false,i.1)) (hfrac true (true,i.2)))
  calc
    _ ≤ sizes n * (B + B) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hlegs hL₀) hshift
    _ ≤ (2 * B + 1) * sizes n := by linarith only [hL]

private theorem prefixWeight_clean_bound :
    ∃ D > (0 : ℝ), ∀ (L : ℝ), 0 ≤ L → ∀ i : Path,
      prefixWeight c (L • jointLoad l r i) ≤ D * L ∧
        prefixWeight c (-(L • jointLoad l r i)) ≤ D * L := by
  let D : ℝ := 1 + ∑ i : Path, prefixWeight c (jointLoad l r i)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => prefixWeight_nonneg c (jointLoad l r i))
  refine ⟨D, hD, fun L hL i => ?_⟩
  have hD' : prefixWeight c (jointLoad l r i) ≤ D := by
    dsimp only [D]
    linarith only [Finset.single_le_sum
      (fun j _ => prefixWeight_nonneg c (jointLoad l r j)) (Finset.mem_univ i)]
  have hpos : prefixWeight c (L • jointLoad l r i) ≤ D * L := by
    rw [prefixWeight_smul, abs_of_nonneg hL, mul_comm D]
    exact mul_le_mul_of_nonneg_left hD' hL
  refine ⟨hpos, ?_⟩
  rwa [show -(L • jointLoad l r i) = (-1 : ℝ) • (L • jointLoad l r i) from
    (neg_one_smul ℝ _).symm, prefixWeight_smul, abs_neg, abs_one, one_mul]


private theorem pathMeanBound_mono {A : Spectrum x.H} {ρ : State x.H} {B C : ℝ}
    (h : MeanBound ρ A B) (hBC : B ≤ C) : MeanBound ρ A C :=
  ⟨h.1.trans (ENNReal.ofReal_le_ofReal hBC), h.2.trans hBC⟩

private theorem pathMemoryReset_mono {s : Canonical.Paths.Stored w R L} {B C : ℝ}
    (h : Gate.MemoryReset s B) (hBC : B ≤ C) (hL : 0 < L) : Gate.MemoryReset s C := by
  obtain ⟨regular, fresh, start, U, packet, product, continuous, zero, commutant, weyl, endpoint, angles⟩ := h
  refine ⟨regular, fresh, start, U, packet, product, continuous, zero, commutant, weyl, endpoint, ?_⟩
  intro θ hθ
  obtain ⟨ρ, law, price⟩ := angles θ hθ
  exact ⟨ρ, law, pathMeanBound_mono price (div_le_div_of_nonneg_right hBC hL.le)⟩

private theorem prefixNumber_unload (S : Sectors x.H) (hs : x.F = S.fock c.hbar)
    (A : Shear c) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    (number : PathHalfMeanShift S x.F.number (fun z => normAmp (amplitude c.hbar z)))
    (hL : 0 < L) (σ : State x.H) (i : Path) {B D : ℝ} (hB : 0 ≤ B)
    (hInv : prefixWeight c (-(L • jointLoad l r i)) ≤ D * L)
    (hLoad : (inFrame (prefixChart x L).symm (inFrame (load w l r L 0 i) σ)).mean x.F.number ≤
      ENNReal.ofReal (B * L ^ 2)) :
    (inFrame (prefixChart x L).symm σ).mean x.F.number ≤
      ENNReal.ofReal (((Real.sqrt B + D) * L) ^ 2) := by
  let z := L • jointLoad l r i
  let ρ := inFrame (prefixChart x L).symm σ
  have hz : commutingShift z = 0 := by
    simpa only [z, ← prefixLabel_endpoint i] using
      prefixLabel_commuting (l := l) (r := r) (L := L) 0 i 1 0
  have hLoadOp : load w l r L 0 i = w.W (dilate L (amplitude c.hbar z)) := by
    simp only [load, Pi.zero_apply, show momentumPulse (0 : Test) = 0 from rfl, add_zero, z]
  rw [hLoadOp, prefixCutState S hs A b hBoundary hL z hz] at hLoad
  have hBD : B * L ^ 2 = (Real.sqrt B * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]
  rw [hBD] at hLoad
  have hBack := number (inFrame (S.displacement (amplitude c.hbar z)) ρ) (-z)
    (Real.sqrt B * L) (by positivity) hLoad
  have hId : inFrame (S.displacement (amplitude c.hbar (-z)))
      (inFrame (S.displacement (amplitude c.hbar z)) ρ) = ρ := by
    rw [amplitude_neg_label, ← S.displacement_symm (amplitude_valid c.quantum z)]
    apply prefixDensity_eq
    funext n
    exact LinearIsometryEquiv.symm_apply_apply _ _
  rw [hId] at hBack
  refine hBack.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by
    exact add_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_ 2))
  have hSize := (prefixWeight_sizes c (-z)).2.trans hInv
  nlinarith only [hSize]

set_option maxHeartbeats 1000000 in
/-- On the one stored reset family, the two ordinary half-order inequalities
price the actual partial physical reductions, the cut number after pulling
back by the assigned identification, and the coherent encoder. The same
budget bounds the cut and true energy means of the fully perturbed loads. -/
theorem pathReset_prefixCost_family {f : Factors x} (hf : Assigned x f)
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {K Y : Hilbert} (J₀ : Split x.H pathMemory Y)
    (F : ∀ L > (8 : ℝ), Split pathMemory K x.H)
    (he : ∀ L p a b, (F L p).left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b))
    (stock : ∀ L > (8 : ℝ), State x.H)
    {C₀ E₀ B₀ : ℝ} (hC₀ : 0 ≤ C₀) (hE₀ : 0 ≤ E₀) (hB₀ : 0 ≤ B₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v))
    (base : ∀ L p, let s := pathStored_of_field_split w R (F L p) J₀ (he L p)
      Gate.MemoryReset s B₀ ∧ Reduced J₀.left.pull s.blank (stock L p) ∧
        MeanBound (stock L p) x.D.energy (B₀/L) ∧
        (inFrame (x.J.symm.trans (x.F.scaling L).symm) (stock L p)).mean x.F.energy ≤
          ENNReal.ofReal E₀)
    (energy : PathHalfMeanShift S x.F.energy (fun z => normAmp (energyData c z)))
    (number : PathHalfMeanShift S x.F.number (fun z => normAmp (amplitude c.hbar z))) :
    ∀ sizes h delay, ErrorClass sizes h delay → ∃ B > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
      Gate.PrefixCost (pathStored_of_field_split w R (F (sizes n) p) J₀ (he (sizes n) p)) (h n) B ∧
        ∀ i : Path,
          let ρ := inFrame (load w l r (sizes n) (h n) i) (stock (sizes n) p)
          (inFrame x.J.symm ρ).mean x.F.energy ≤ ENNReal.ofReal (B * sizes n) ∧
            ρ.mean x.D.energy ≤ ENNReal.ofReal (B * sizes n) := by
  intro sizes h delay cls
  obtain ⟨Bn, hBn, caps⟩ := pathReset_fractionalCutNumber hf w R S A b hBoundary hs J₀
  obtain ⟨D₀, hD₀, hClean⟩ := prefixWeight_clean_bound (c := c) (l := l) (r := r)
  obtain ⟨D₁, hD₁, hPerturbed⟩ := prefixWeight_bound (c := c) (l := l) (r := r) cls
  let D := D₀ + D₁
  let E := (Real.sqrt E₀ + D) ^ 2
  let N := (Real.sqrt Bn + D₀ + D) ^ 2
  let P := C₀ * E + N + Bn
  let B := 1 + B₀ + 4 * P + E
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 ≤ E := sq_nonneg _
  have hN : 0 ≤ N := sq_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hBP : 4 * P ≤ B := by dsimp only [B]; linarith
  have hBB : B₀ ≤ B := by dsimp only [B]; linarith
  have hPB : P ≤ B := by linarith
  have hEB : E ≤ B := by dsimp only [B]; linarith
  have hD₁D : D₁ ≤ D := by dsimp only [D]; linarith
  have hEP : C₀ * E ≤ P := by dsimp only [P]; linarith only [hN, hBn]
  have hNP : N ≤ P := by dsimp only [P]; linarith only [hBn, mul_nonneg hC₀ hE]
  have hNB : Bn ≤ P := by dsimp only [P]; linarith only [hN, mul_nonneg hC₀ hE]
  have hb : 0 < B := by dsimp only [B]; linarith
  refine ⟨B, hb, ?_⟩
  filter_upwards [hPerturbed] with n hn
  intro p
  let L := sizes n
  let s := pathStored_of_field_split w R (F L p) J₀ (he L p)
  let σ := stock L p
  have hL : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  obtain ⟨hReset, hStock, hStockPrice, hCut⟩ := base L p
  have hσ : Reduced s.J.left.pull s.blank σ := hStock
  have hNumberBlank := prefixNumber_unload S hs A b hBoundary number hL σ (0,0)
    hBn (hClean L hL.le (0,0)).2
    (prefixLoadedNumber s p hσ (0,0) (fun k hk => caps L p (F L p) (he L p) 1 (0,0) k hk))
  have hPrice (z : Label) (hz : commutingShift z = 0) (hSize : prefixWeight c z ≤ D * L) :
      let ρ := inFrame (w.W (dilate L (amplitude c.hbar z))) σ
      MeanBound ρ x.D.energy (P * L) ∧
        MeanBound (inFrame x.J.symm ρ) x.F.number (P * L ^ 2) ∧
        (inFrame x.J.symm ρ).mean x.F.energy ≤ ENNReal.ofReal (E * L) := by
    intro ρ
    have heq : inFrame (prefixChart x L).symm ρ =
        inFrame (S.displacement (amplitude c.hbar z)) (inFrame (prefixChart x L).symm σ) :=
      prefixCutState S hs A b hBoundary hL z hz σ
    have hmE := energy (inFrame (prefixChart x L).symm σ) z (Real.sqrt E₀)
      (Real.sqrt_nonneg _) (by simpa only [Real.sq_sqrt hE₀, prefixChart, LinearIsometryEquiv.symm_trans, σ] using hCut)
    have hmN := number (inFrame (prefixChart x L).symm σ) z ((Real.sqrt Bn + D₀) * L)
      (by positivity) hNumberBlank
    have hBudgetE : (inFrame (prefixChart x L).symm ρ).mean x.F.energy ≤ ENNReal.ofReal (E * L ^ 2) := by
      rw [heq]
      refine hmE.trans (ENNReal.ofReal_le_ofReal ?_)
      change (Real.sqrt E₀ + normAmp (energyData c z)) ^ 2 ≤ (Real.sqrt E₀ + D) ^ 2 * L ^ 2
      rw [← mul_pow]
      apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _ 2
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (Real.sqrt_nonneg E₀) hL₁)
        ((prefixWeight_sizes c z).1.trans hSize)
    have hTrue := physicalMeanBound_of_cut S hs hL (mul_nonneg hE (sq_nonneg L)) hC₀ form ρ hBudgetE
    have hReal : C₀ * (E * L ^ 2) / L = (C₀ * E) * L := by field_simp
    rw [hReal] at hTrue
    change (inFrame (x.F.scaling L).symm (inFrame x.J.symm ρ)).mean x.F.energy ≤ _ at hBudgetE
    rw [freeComovingMean S hs hL] at hBudgetE
    have hOrdinary := mean_le_div_of_scaled hL hBudgetE
    rw [show E * L ^ 2 / L = E * L by field_simp] at hOrdinary
    refine ⟨pathMeanBound_mono hTrue (mul_le_mul_of_nonneg_right hEP hL.le),
      ⟨?_, by positivity⟩, hOrdinary⟩
    rw [← prefixNumberMean_eq hL, heq]
    refine hmN.trans (ENNReal.ofReal_le_ofReal ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right hNP (sq_nonneg L))
    change ((Real.sqrt Bn + D₀) * L + normAmp (amplitude c.hbar z))^2 ≤
      (Real.sqrt Bn + D₀ + D)^2 * L^2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by
      exact add_nonneg (by positivity) (Real.sqrt_nonneg _))
      (by nlinarith only [(prefixWeight_sizes c z).2.trans hSize]) 2
  have hEncode : Canonical.Paths.transfer s (4 * P) := by
    apply PathPeak.transfer_of_path_charges hP hL.le (pathGates hL) (pathEncoding_endpoint s p)
    intro t ht i k hk
    refine ⟨pathEncoding_charge_le_of_loaded s p t i _ ?_, ?_⟩
    · intro j U
      rw [prefixLoadedRead s hσ]
      apply prefixCappedRead hk
      have hA : commutingShift (L • jointLoad l r j) = 0 := by
        rw [← prefixLabel_endpoint j]
        exact prefixLabel_commuting 0 j 1 0
      have hj := (hPrice (L • jointLoad l r j) hA
        ((hClean L hL.le j).1.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hL.le))).1
      simpa only [load, Pi.zero_apply, show momentumPulse (0 : Test) = 0 from rfl, add_zero] using hj
    · have hCap := caps L p (F L p) (he L p) t i k hk
      exact hCap.trans (mul_le_mul_of_nonneg_right hNB (sq_nonneg L))
  refine ⟨⟨pathMemoryReset_mono hReset hBB hL, ?_,
    ⟨σ, hσ, pathMeanBound_mono hStockPrice (div_le_div_of_nonneg_right hBB hL.le)⟩, ?_⟩, ?_⟩
  · obtain ⟨gates, endpoint, bound⟩ := hEncode
    refine ⟨gates, endpoint, fun t ht v hv k hk => ?_⟩
    exact ⟨(bound t ht v hv k hk).1.trans (mul_le_mul_of_nonneg_right hBP hL.le),
      (bound t ht v hv k hk).2.trans (mul_le_mul_of_nonneg_right hBP (sq_nonneg L))⟩
  · intro i t ht e he
    let z := prefixLabel l r L (h n) i t e
    let U := w.W (dilate L (amplitude c.hbar z))
    let ρ := inFrame U σ
    have hSize := (hn i t ht e he).trans (mul_le_mul_of_nonneg_right hD₁D hL.le)
    obtain ⟨hTrue, hNumber, _⟩ := hPrice z (prefixLabel_commuting (h n) i t e) hSize
    exact ⟨ρ, prefixReduced hσ U, pathMeanBound_mono hTrue (mul_le_mul_of_nonneg_right hPB hL.le),
      inFrame x.J.symm ρ, pushed x.J.symm ρ,
      pathMeanBound_mono hNumber (mul_le_mul_of_nonneg_right hPB (sq_nonneg L))⟩
  · intro i ρ
    let z := prefixLabel l r L (h n) i 1 1
    have hEnd : z = L • jointLoad l r i + momentumPulse (h n i) := by
      change prefixLabel l r L (h n) i 1 1 = _
      rw [← prefixLabel_endpoint i]
      simp only [prefixLabel, Pi.one_apply, one_smul, zero_smul, add_zero]
    have hOne : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hSize := (hn i 1 (fun _ => hOne) 1 hOne).trans (mul_le_mul_of_nonneg_right hD₁D hL.le)
    obtain ⟨hTrue, _, hOrdinary⟩ := hPrice z (prefixLabel_commuting (h n) i 1 1) hSize
    change (inFrame x.J.symm (inFrame (load w l r L (h n) i) σ)).mean x.F.energy ≤ _ ∧
      (inFrame (load w l r L (h n) i) σ).mean x.D.energy ≤ _
    rw [load, ← hEnd]
    exact ⟨hOrdinary.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hEB hL.le)),
      hTrue.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPB hL.le))⟩


/-- The ordinary energy budget for the original field blank is the
all-angle price evaluated at the physical reset endpoint. -/
theorem pathReset_endpointCutMean (w : Field x) (R : Reset l r c) {K Y : Hilbert}
    (F : Split pathMemory K x.H) (J₀ : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (QG.Oscillator.weylCoord 1 q p)) *
        D.right.pull (unitaryOp (QG.Oscillator.weylCoord 1 u v)) =
          unitaryOp (QG.Oscillator.weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) =
      coordinateVacuum (4+4))
    {E₀ : ℝ} (σ : State x.H)
    (hσ : Reduced J₀.left.pull (pathStored_of_field_split w R F J₀ he).blank σ)
    (price : ∀ θ ∈ Gate.resetAngles, ∀ ρ : State x.H,
      Reduced (pullOp (pathPhysicalRotation F J₀ D θ) ∘ J₀.left.pull) (pathResetStart R J₀) ρ →
      (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal E₀) :
    (inFrame (x.J.symm.trans (x.F.scaling L).symm) σ).mean x.F.energy ≤ ENNReal.ofReal E₀ := by
  have hAngle : Gate.resetEndpoint ∈ Gate.resetAngles := by
    intro i
    change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
    exact ⟨by positivity, le_rfl⟩
  have hEnd := pathPhysicalRotation_endpoint w R F J₀ D he hD hDv
  exact price Gate.resetEndpoint hAngle σ (fun T => (hσ T).trans (hEnd (J₀.left.pull T)))


/-- The ordinary vector-to-density estimates give both premises on the
assigned ordinary Fock identification. -/
theorem pathHalfMeanShift_of_fock (S : Sectors x.H) (hs : x.F = S.fock c.hbar) :
    PathHalfMeanShift S x.F.energy (fun z => normAmp (energyData c z)) ∧
      PathHalfMeanShift S x.F.number (fun z => normAmp (amplitude c.hbar z)) := by
  rw [hs]
  constructor
  · intro ρ z B hB hm
    have hX := QG.Canonical.CarrierLabels.smoothLabels c z 0
    have hEq : xWeight 0 (energyData c z) = energyData c z := by
      funext k i
      simp [xWeight, weightedAmp]
    have hw : Amplitude (energyData c z) := by
      rwa [X, hEq] at hX
    exact ordinary_displacement_energy_mean S c.quantum (amplitude_valid c.quantum z) hw ρ hB hm
  · intro ρ z B hB hm
    exact ordinary_displacement_number_mean S c.quantum (amplitude_valid c.quantum z) ρ hB hm

end QG.Scalar.Laboratory
