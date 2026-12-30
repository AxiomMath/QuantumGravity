import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWaveGauge
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialAction
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricCauchyRates
import QG.Scalar.Geometry.Spacetime.ADMLegendre
import QG.Canonical.Gradient
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! Finite-order harmonic Cauchy data on the same Fourier-priced ADM slice. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry QG.Canonical

private theorem matSmooth_det {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} {F : Space3 → Matrix I I ℝ} (hF : MatSmooth n F) :
    ContDiff ℝ n (fun x => (F x).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hF (σ i) i)

private theorem matSmooth_inv {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} {F : Space3 → Matrix I I ℝ} (hF : MatSmooth n F) (hdet : ∀ x, (F x).det ≠ 0) :
    MatSmooth n (fun x => (F x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((matSmooth_det hF).inv hdet).mul
  apply matSmooth_det
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private def admMetricVelocity (c : Constants) (y : Amp) (a : Aux) (r : Space3) : Mat3 :=
  let h := spatialMetric c y a
  let P := spatialMomentum c y a
  let N := 1 + a.2.1 r
  Matrix.of fun i j =>
    2 * N * ADM.canonicalSecondForm c.gamma (h r) (P r) i j +
      lieMetric h a.2.2 i j r

private theorem admMetricVelocity_symm {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hh : ∀ r, (spatialMetric c y a r).PosDef)
    (r : Space3) : (admMetricVelocity c y a r).IsSymm := by
  have hs (x : Space3) : (spatialMetric c y a x).IsSymm := isHermitian_iff_isSymm.mp (hh x).1
  have hP : (spatialMomentum c y a r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [spatialMomentum, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hy j i).2, show kr j i = kr i j by simp only [kr, eq_comm]]
    ring
  let h := spatialMetric c y a r
  let P := spatialMomentum c y a r
  have hPh : (h * P * h).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, (hs r).eq, hP.eq, Matrix.mul_assoc]
  have hK : (ADM.canonicalSecondForm c.gamma h P).IsSymm := by
    unfold ADM.canonicalSecondForm
    exact (hPh.sub ((hs r).smul _)).smul _
  apply Matrix.IsSymm.ext
  intro i j
  have he : (fun x => spatialMetric c y a x j i) = fun x => spatialMetric c y a x i j :=
    funext fun x => (hs x).apply i j
  have hK' : ADM.canonicalSecondForm c.gamma (spatialMetric c y a r) (spatialMomentum c y a r) j i =
      ADM.canonicalSecondForm c.gamma (spatialMetric c y a r) (spatialMomentum c y a r) i j :=
    hK.apply i j
  simp only [admMetricVelocity, Matrix.of_apply, hK', lieMetric, entryD, he]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [(hs r).apply i k, (hs r).apply j k, add_right_comm]

private def uncorrectedJet (c : Constants) (y : Amp) (a : Aux) (r : Space3) : Index → Tensor :=
  Fin.cases (Matrix.of fun i j => Fin.cases 0
    (fun k : Axis => Fin.cases 0 (fun l : Axis => admMetricVelocity c y a r k l) j) i)
    (fun i => matD (liftMetric c y a) i r)

private def metricVelocity (c : Constants) (y : Amp) (a : Aux) (r : Space3) : Tensor :=
  harmonicCauchyJet (liftMetric c y a r)⁻¹ (uncorrectedJet c y a r) 0

private theorem matSmooth_liftMetric {n : ℕ} {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ n f) :
    MatSmooth n (liftMetric c y a) := by
  have hu : ContDiff ℝ n a.1.1 := ha _ (by simp [auxFields])
  have hN : ContDiff ℝ n (fun r => 1 + a.2.1 r) :=
    contDiff_const.add (ha _ (by simp [auxFields]))
  have hV (i : Axis) : ContDiff ℝ n (a.2.2 i) := ha _ (auxiliarySlot_mem a (true, some i))
  have hh : MatSmooth n (spatialMetric c y a) := fun i j =>
    ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth_order hy (tt i j) n))
  have hb (i : Axis) : ContDiff ℝ n (fun r => ∑ j, spatialMetric c y a r i j * a.2.2 j r) :=
    ContDiff.sum fun j _ => (hh i j).mul (hV j)
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · exact ((hN.pow 2).neg).add (ContDiff.sum fun k _ => (hb k).mul (hV k))
  · exact hb j
  · exact hb i
  · exact hh i j

private theorem smooth_cauchyVelocities {n : ℕ} {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ (n + 1 : ℕ) f)
    (hm : ∀ r, (spatialMetric c y a r).PosDef ∧ 0 < 1 + a.2.1 r) :
    MatSmooth n (metricVelocity c y a) ∧
      ContDiff ℝ n (fun r => scalarGradient c y a r 0) := by
  have hG := matSmooth_liftMetric (c := c) hy ha
  have hGn := hG.of_le (Nat.le_succ n)
  have hB := matSmooth_inv hGn (fun r => by
    rw [liftMetric, ADM.det_assemble _ _ _ (isHermitian_iff_isSymm.mp (hm r).1.1)]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hm r).2.ne')) (hm r).1.det_pos.ne')
  have hlow (f : Function3) (hf : f ∈ auxFields a) : ContDiff ℝ n f :=
    (ha f hf).of_le (by exact_mod_cast Nat.le_succ n)
  have hN : ContDiff ℝ n (fun r => 1 + a.2.1 r) :=
    contDiff_const.add (hlow _ (by simp [auxFields]))
  have hV (i : Axis) : ContDiff ℝ n (a.2.2 i) := hlow _ (auxiliarySlot_mem a (true, some i))
  have hdV (i j : Axis) : ContDiff ℝ n (partialD (a.2.2 i) j) :=
    partialD_smooth (ha _ (auxiliarySlot_mem a (true, some i))) j
  have hdY (i j : Axis) : ContDiff ℝ n (partialD (a.1.2 i) j) :=
    partialD_smooth (ha _ (auxiliarySlot_mem a (false, some i))) j
  have hh : MatSmooth (n + 1) (spatialMetric c y a) := fun i j => hG i.succ j.succ
  have hhn := hh.of_le (Nat.le_succ n)
  have hP : MatSmooth n (spatialMomentum c y a) := fun i j =>
    ((((velocity_smooth_order hy (tt i j) n).div_const c.kappa).add
      (hdY i j)).add (hdY j i)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hdY k k))
  have hVolume := (matSmooth_det hhn).sqrt (fun r => (hm r).1.det_pos.ne')
  have hv (r : Space3) : Real.sqrt (spatialMetric c y a r).det ≠ 0 :=
    (Real.sqrt_pos.mpr (hm r).1.det_pos).ne'
  have hDot : ContDiff ℝ n (fun r => dot3 (spatialMetric c y a r) (spatialMomentum c y a r)) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hhn i j).mul (hP i j)
  have hK : MatSmooth n (fun r => ADM.canonicalSecondForm c.gamma
      (spatialMetric c y a r) (spatialMomentum c y a r)) := fun i j =>
    (contDiff_const.div hVolume hv).mul
      (((hhn.mul hP).mul hhn i j).sub ((hDot.div_const 2).mul (hhn i j)))
  have hU : MatSmooth n (admMetricVelocity c y a) := fun i j =>
    ((contDiff_const.mul hN).mul (hK i j)).add (ContDiff.sum fun k _ =>
      (((hV k).mul (hh.diff k i j)).add ((hhn k j).mul (hdV k i))).add
        ((hhn i k).mul (hdV k j)))
  have hJ (k : Index) : MatSmooth n (fun r => uncorrectedJet c y a r k) := by
    intro i j
    refine Fin.cases ?_ (fun k => hG.diff k i j) k
    refine Fin.cases contDiff_const (fun i => Fin.cases contDiff_const (hU i) j) i
  refine ⟨harmonicCauchyJet_matSmooth hB hJ (fun r => ?_) 0, ?_⟩
  · rw [liftMetric, inverse_assemble_time_time _ _ _ (hm r).1 (hm r).2]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (hm r).2.ne')
  · have hp : ContDiff ℝ n (velocity y sc) := velocity_smooth_order hy sc n
    have hq : ContDiff ℝ (n+1 : ℕ) (position y sc) := position_smooth_order hy sc (n+1)
    exact ((hN.mul hp).div hVolume hv).add
      (ContDiff.sum fun i _ => (hV i).mul (partialD_smooth hq i))

private def affineCauchyExtension (τ : ℝ) (f v : Function3) (p : ScalarModel.Four) : ℝ :=
  f p.2 + (p.1 - τ) * v p.2

private theorem affineCauchyExtension_contDiff {n : ℕ} (τ : ℝ) {f v : Function3}
    (hf : ContDiff ℝ n f) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (affineCauchyExtension τ f v) :=
  (hf.comp contDiff_snd).add ((contDiff_fst.sub contDiff_const).mul (hv.comp contDiff_snd))

private theorem affineCauchyExtension_at (τ : ℝ) (f v : Function3) (x : Space3) :
    affineCauchyExtension τ f v (τ, x) = f x := by simp [affineCauchyExtension]

private theorem affineCauchyExtension_time (τ : ℝ) {f v : Function3}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (r : Space3) :
    d4 (affineCauchyExtension τ f v) 0 (τ, r) = v r := by
  rw [ADM.d4_time ((affineCauchyExtension_contDiff τ hf hv).differentiable one_ne_zero _)]
  have h := ((hasDerivAt_id τ).sub_const τ).mul_const (v r)
  simpa only [affineCauchyExtension, id_eq, one_mul] using (h.const_add (f r)).deriv

private theorem affineCauchyExtension_space (τ : ℝ) {f v : Function3}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (r : Space3) (i : Axis) :
    d4 (affineCauchyExtension τ f v) i.succ (τ, r) = partialD f i r := by
  rw [ADM.d4_space ((affineCauchyExtension_contDiff τ hf hv).differentiable one_ne_zero _) i]
  rw [show (fun x => affineCauchyExtension τ f v (τ, x)) = f from
    funext (affineCauchyExtension_at τ f v)]

private def cauchyExtension (c : Constants) (y : Amp) (a : Aux) (τ : ℝ) : Development :=
  (fun p => Matrix.of fun i j => affineCauchyExtension τ
    (fun r => liftMetric c y a r i j) (fun r => metricVelocity c y a r i j) p,
    affineCauchyExtension τ (position y sc) (fun r => scalarGradient c y a r 0))

private theorem shift_differentiableAt {g : Metric4} {p : ScalarModel.Four}
    (hG : ∀ a b, DifferentiableAt ℝ (fun x => g x a b) p)
    (hp : (spatialBlock (g p)).PosDef) (i : Axis) :
    DifferentiableAt ℝ (fun x => shiftOf (g x) i) p := by
  have hD (F : ScalarModel.Four → Mat3) (hF : ∀ a b, DifferentiableAt ℝ (fun x => F x a b) p) :
      DifferentiableAt ℝ (fun x => (F x).det) p := by
    have hprod (σ : Equiv.Perm Axis) (s : Finset Axis) :
        DifferentiableAt ℝ (fun x => ∏ a ∈ s, F x (σ a) a) p := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℝ)
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hF (σ a) a).mul ih
    simp only [Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun σ _ => (hprod σ Finset.univ).const_mul _
  have hS (a b : Axis) : DifferentiableAt ℝ (fun x => spatialBlock (g x) a b) p :=
    hG a.succ b.succ
  unfold shiftOf
  apply DifferentiableAt.fun_sum
  intro j _
  apply DifferentiableAt.mul ?_ (hG 0 j.succ)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((hD _ hS).inv hp.det_pos.ne').mul
  apply hD
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hS a b

/-- The canonical first jet can be realized by a finite-regularity
extension satisfying the ADM velocity identities and the wave gauge on the
entire Cauchy slice. The extension is affine in time. -/
theorem exists_harmonicCauchyExtension_with_metricJet {n : ℕ} (hn : 1 ≤ n)
    (c : Constants) (y : Amp) (a : Aux) (τ : ℝ)
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ (n + 1 : ℕ) f)
    (hm : ∀ r, (spatialMetric c y a r).PosDef ∧ 0 < 1 + a.2.1 r) :
    ∃ Z : Development, developsFrom Z τ c y a ∧
      (∀ r, waveGauge Z.1 (τ, r)) ∧
      (∀ p, (Z.1 p).IsSymm) ∧
      (∀ i j, ContDiff ℝ n (fun p => Z.1 p i j)) ∧ ContDiff ℝ n Z.2 ∧
      (∀ i j, ContDiff ℝ n (fun r => d4 (fun p => Z.1 p i j) 0 (τ, r))) ∧
      ContDiff ℝ n (fun r => d4 Z.2 0 (τ, r)) ∧
      (∀ (r : Space3) (k i j : Index), d4 (fun p => Z.1 p i j) k (τ, r) =
        harmonicCauchyJet (liftMetric c y a r)⁻¹
          (rawMetricCauchyJet c (baseDensityValues c y a r) (baseDensityRates c y a r)) k i j) ∧
      (∀ r, d4 Z.2 0 (τ, r) = scalarGradient c y a r 0) := by
  let Z := cauchyExtension c y a τ
  have hG := (matSmooth_liftMetric (c := c) hy ha).of_le (Nat.le_succ n)
  obtain ⟨hU, hφ₁⟩ := smooth_cauchyVelocities hy ha hm
  have hφ : ContDiff ℝ n (position y sc) := position_smooth_order hy sc n
  have hg (r : Space3) : Z.1 (τ, r) = liftMetric c y a r := by
    ext i j
    exact affineCauchyExtension_at τ (fun x => liftMetric c y a x i j)
      (fun x => metricVelocity c y a x i j) r
  have hφ₀ (r : Space3) : Z.2 (τ, r) = position y sc r :=
    affineCauchyExtension_at τ (position y sc) (fun x => scalarGradient c y a x 0) r
  have hG₁ := hG.of_le hn
  have hU₁ := hU.of_le hn
  have hφl := hφ.of_le (by exact_mod_cast hn : (1 : WithTop ℕ∞) ≤ n)
  have hφ₁l := hφ₁.of_le (by exact_mod_cast hn : (1 : WithTop ℕ∞) ≤ n)
  have ht (r : Space3) (i j : Index) :
      d4 (fun p => Z.1 p i j) 0 (τ, r) = metricVelocity c y a r i j :=
    affineCauchyExtension_time τ (hG₁ i j) (hU₁ i j) r
  have hs (r : Space3) (i j : Index) (k : Axis) :
      d4 (fun p => Z.1 p i j) k.succ (τ, r) = matD (liftMetric c y a) k r i j :=
    affineCauchyExtension_space τ (hG₁ i j) (hU₁ i j) r k
  have hφt (r : Space3) : d4 Z.2 0 (τ, r) = scalarGradient c y a r 0 :=
    affineCauchyExtension_time τ hφl hφ₁l r
  have hφs (r : Space3) (i : Axis) : d4 Z.2 i.succ (τ, r) = partialD (position y sc) i r :=
    affineCauchyExtension_space τ hφl hφ₁l r i
  have hGsym (r : Space3) : (liftMetric c y a r).IsSymm :=
    ADM.assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hm r).1.1)
  have hUsym (r : Space3) : (metricVelocity c y a r).IsSymm := by
    apply harmonicCauchyJet_symm
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · apply Matrix.IsSymm.ext
      intro i j
      refine Fin.cases (Fin.cases rfl (fun _ => rfl) j)
        (fun i => Fin.cases rfl (fun j => ?_) j) i
      exact (admMetricVelocity_symm hy (fun r => (hm r).1) r).apply i j
    · apply Matrix.IsSymm.ext
      intro j k
      have he : (fun r => liftMetric c y a r j k) = fun r => liftMetric c y a r k j :=
        funext fun r => (hGsym r).apply k j
      simp only [uncorrectedJet, Fin.cases_succ, matD_apply, he]
  have hsym (p : ScalarModel.Four) : (Z.1 p).IsSymm :=
    (hGsym p.2).add ((hUsym p.2).smul (p.1 - τ))
  have hgs (i j : Index) : ContDiff ℝ n (fun p => Z.1 p i j) :=
    affineCauchyExtension_contDiff τ (hG i j) (hU i j)
  refine ⟨Z, ?_, ?_, hsym, hgs, affineCauchyExtension_contDiff τ hφ hφ₁, ?_, ?_, ?_, hφt⟩
  · intro r
    have hBlock : spatialBlock (Z.1 (τ, r)) = spatialMetric c y a r :=
      (congrArg spatialBlock (hg r)).trans (Energy.spatialBlock_assemble ..)
    have hShift (x : Space3) : shiftOf (Z.1 (τ, x)) = fun i => a.2.2 i x :=
      (congrArg shiftOf (hg x)).trans (Energy.shiftOf_assemble _ _ _ (hm x).1)
    have hLapse : lapseOf (Z.1 (τ, r)) = 1 + a.2.1 r :=
      (congrArg lapseOf (hg r)).trans (Energy.lapseOf_assemble _ _ _ (hm r).1 (hm r).2)
    have hShiftD (i j : Axis) :
        d4 (fun p => shiftOf (Z.1 p) i) j.succ (τ, r) = partialD (a.2.2 i) j r := by
      rw [ADM.d4_space (shift_differentiableAt
        (fun a b => ((hgs a b).of_le (by exact_mod_cast hn : (1 : WithTop ℕ∞) ≤ n)).differentiable
          one_ne_zero _) (by simpa only [hBlock] using (hm r).1) i) j]
      rw [show (fun x => shiftOf (Z.1 (τ, x)) i) = a.2.2 i from
        funext fun x => congrFun (hShift x) i]
    refine ⟨hg r, hφ₀ r, ?_, fun i j => ?_⟩
    · rw [hφt, hLapse, hBlock, hShift]
      simp only [hφs]
      rfl
    · rw [ht, hLapse, hBlock, hShift]
      simp only [hs, hShiftD, metricVelocity, harmonicCauchyJet_spatialVelocity,
        uncorrectedJet, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply]
      rfl
  · intro r
    let g := Z.1
    let p : ScalarModel.Four := (τ, r)
    have hinv : IsUnit (g p).det := by
      rw [show g p = liftMetric c y a r from hg r,
        liftMetric, ADM.det_assemble _ _ _ (isHermitian_iff_isSymm.mp (hm r).1.1)]
      exact isUnit_iff_ne_zero.mpr
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hm r).2.ne')) (hm r).1.det_pos.ne')
    have hFirst (k : Index) : Gauge.matrixD g k p =
        harmonicCauchyJet (liftMetric c y a r)⁻¹ (uncorrectedJet c y a r) k := by
      refine Fin.cases ?_ (fun k => ?_) k
      · ext i j
        exact ht r i j
      · rw [harmonicCauchyJet_spatial]
        ext i j
        exact hs r i j k
    have hSource (i : Index) : Gauge.harmonicSource g i p = 0 := by
      change cauchyHarmonicSource (g p)⁻¹ (fun k => Gauge.matrixD g k p) i = 0
      simp only [hFirst, show g p = liftMetric c y a r from hg r]
      apply harmonicCauchyJet_source_zero _ (hGsym r).inv
      rw [liftMetric, inverse_assemble_time_time _ _ _ (hm r).1 (hm r).2]
      exact div_ne_zero (by norm_num) (pow_ne_zero _ (hm r).2.ne')
    let Γ : Index → ℝ := fun i => Gauge.contractedConnection g i p
    have hmul : g p *ᵥ Γ = 0 := by
      funext i
      exact (Gauge.harmonicSource_eq_lowered hinv (Eventually.of_forall hsym) i).symm.trans
        (hSource i)
    have hzero := congrArg (fun v => (g p)⁻¹ *ᵥ v) hmul
    rw [mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec, mulVec_zero] at hzero
    exact fun i => congrFun hzero i
  · intro i j
    rw [funext fun r => ht r i j]
    exact hU i j
  · rw [funext hφt]
    exact hφ₁
  · intro r k i j
    have hD (f : Function3) (hf : f ∈ auxFields a) : DifferentiableAt ℝ f r := by
      have h₁ : (1 : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 n
      exact ((ha f hf).of_le h₁).differentiable one_ne_zero r
    have hRaw : rawMetricCauchyJet c (baseDensityValues c y a r) (baseDensityRates c y a r) =
        uncorrectedJet c y a r := by
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · rw [rawMetricCauchyJet_time]
        ext i j
        refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => ?_) j) i
        simp only [uncorrectedJet, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          admMetricVelocity, baseDensityValues, baseDensityRates, densityValues, densityRates,
          Energy.metric_data, Energy.momentum_data, metricLieOfRates, lieMetric]
        rfl
      · exact rawMetricCauchyJet_space c y a r
          (fun i j => (hG₁ i.succ j.succ).differentiable one_ne_zero r)
          (hD _ (auxiliarySlot_mem a (true, none)))
          (fun l => hD _ (auxiliarySlot_mem a (true, some l))) l
    rw [hRaw]
    refine Fin.cases (ht r i j) (fun l => ?_) k
    rw [harmonicCauchyJet_spatial]
    exact hs r i j l

/-- Realize the canonical first jet by a finite-regularity affine extension. -/
theorem exists_harmonicCauchyExtension {n : ℕ} (hn : 1 ≤ n)
    (c : Constants) (y : Amp) (a : Aux) (τ : ℝ)
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ (n + 1 : ℕ) f)
    (hm : ∀ r, (spatialMetric c y a r).PosDef ∧ 0 < 1 + a.2.1 r) :
    ∃ Z : Development, developsFrom Z τ c y a ∧
      (∀ r, waveGauge Z.1 (τ, r)) ∧
      (∀ p, (Z.1 p).IsSymm) ∧
      (∀ i j, ContDiff ℝ n (fun p => Z.1 p i j)) ∧ ContDiff ℝ n Z.2 ∧
      (∀ i j, ContDiff ℝ n (fun r => d4 (fun p => Z.1 p i j) 0 (τ, r))) ∧
      ContDiff ℝ n (fun r => d4 Z.2 0 (τ, r)) := by
  obtain ⟨Z, hz, hg, hs, hm, hφ, hv, hφv, _⟩ :=
    exists_harmonicCauchyExtension_with_metricJet hn c y a τ hy ha hm
  exact ⟨Z, hz, hg, hs, hm, hφ, hv, hφv⟩

end QG.Scalar.Geometry.AuxiliaryPrice
