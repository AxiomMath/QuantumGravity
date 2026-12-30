import QG.Scalar.Laboratory.Resets.CoordinateLowerSector
import QG.Scalar.Laboratory.Resets.FockRawLp

/-! The physical removal row on a white cylinder is the finite sum of
the coordinate annihilation outputs tensored with their one-body modes. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Boson Boson.Removal Recognition Spectral Approximation
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private ordinarySpectrum cylinderNumber_bounded radial fockFactor
  from QG.Scalar.Laboratory.Resets.CylinderNumberTransport
open private occupationInd occupationIndBB lowerSector lowerSector_char normalizedLower
  from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private coordinateTest coordinateChar_total fockTest cylinderVacuumEmbedding
  cylinderVacuumEmbedding_test from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private rawSectorMap rawSectorMap_ae tensorSectorMap tensorSectorMap_ae
  from QG.Scalar.Laboratory.Resets.FockRawLp

variable {n : ℕ} {H : Hilbert}

private theorem configuration_sum {ι : Type} (I : Finset ι) (u : ι → realFrameSpace) :
    configuration (∑ i ∈ I, u i) =ᵐ[volume] ∑ i ∈ I, configuration (u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using config_zero
  | @insert i I hi h =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (config_add _ _).trans (EventuallyEq.rfl.add h)

private theorem assemble_mode (b : WhiteBasis) (a : Fin n → ℝ) :
    ∀ᵐ p : Modes 1 ∂dm 1, modeProd (configuration (assemble b a)) p =
      ∑ i, (a i : ℂ) * modeProd (configuration (b i.val)) p := by
  have h : configuration (assemble b a) =ᵐ[volume]
      ∑ i, (a i : ℂ) • configuration (b i.val) :=
    (configuration_sum Finset.univ (fun i => a i • b i.val)).trans
      (eventuallyEq_sum fun i _ => config_smul (a i) (b i.val))
  have hp : MeasurePreserving (fun p : Shell 1 => p 0) volume volume := by
    rw [volume_pi]
    exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure Space3))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.quasiMeasurePreserving.ae h)]
    with p hp
  simp only [modeProd, Fin.prod_univ_one]
  exact (congrFun hp (p.2 0)).trans (by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul])

private theorem cylinder_number_wave (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (k : ℕ) (v : Osc n) :
    S.wave k (cylinderVacuumEmbedding S b n ((ordinarySpectrum n).bounded (occupationInd k) v))
      =ᵐ[volume] S.wave k (cylinderVacuumEmbedding S b n v) := by
  rw [← cylinderNumber_bounded S b hbar (occupationIndBB k)]
  have h := ShellObservable.number.spectral_bounded S (occupationIndBB k) k
    (cylinderVacuumEmbedding S b n v)
  have hval : occupationInd k (k : ℝ) = 1 := by simp [occupationInd, ind]
  filter_upwards [h] with x hx
  change S.wave k ((S.fock hbar).number.bounded (occupationInd k)
    (cylinderVacuumEmbedding S b n v)) x = occupationInd k (k : ℝ) • _ at hx
  rw [hval, one_smul] at hx
  exact hx

private theorem raw_test_ae (S : Sectors H) (b : WhiteBasis) (k : ℕ) (a : Fin n → ℝ) :
    ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k),
      raw (S.wave (1 + k) (fockTest S b ⟨gaussChar a, gaussBB a⟩)) p.1 p.2 =
        modeProd (configuration (assemble b a)) p.1 *
          S.wave k (fockTest S b ⟨gaussChar a, gaussBB a⟩) p.2.1 p.2.2 := by
  let u := configuration (assemble b a)
  have hu : Amplitude u := config_valid _
  have hv : fockTest S b ⟨gaussChar a, gaussBB a⟩ = radial a • S.expVec u := by
    rw [fockTest, S.joint_M, S.expVec_M, fockFactor,
      smul_inv_smul₀ (show radial a ≠ 0 from Complex.exp_ne_zero _) _]
  have hsurv := (S.wave_smul k (radial a) (S.expVec u)).trans
    ((S.exponential hu k).const_smul _)
  rw [hv]
  filter_upwards [ae_join (d := 1) (S.wave_smul (1 + k) (radial a) (S.expVec u)),
    raw_coherent_ae (d := 1) (n := k) S hu,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hsurv)]
    with p hp hr hs
  change S.wave (1 + k) (radial a • S.expVec u) (Removal.join p.1 p.2).1
    (Removal.join p.1 p.2).2 = radial a * S.wave (1 + k) (S.expVec u)
      (Removal.join p.1 p.2).1 (Removal.join p.1 p.2).2 at hp
  have hs' := congrFun hs p.2.2
  change S.wave k (radial a • S.expVec u) p.2.1 p.2.2 =
    radial a * exponentialSector u k p.2.1 p.2.2 at hs'
  calc
    _ = radial a * Removal.raw (S.wave (1 + k) (S.expVec u)) p.1 p.2 := by
      simp only [Removal.raw, hp]
      ring
    _ = _ := by
      rw [hr, hs']
      change radial a * (modeProd u p.1 * _) = modeProd u p.1 * _
      ring

private theorem cylinderRemoval_bounded (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (k : ℕ) (v : Osc n) :
    ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k),
      raw (S.wave (1 + k) (cylinderVacuumEmbedding S b n v)) p.1 p.2 =
        ∑ i : Fin n, modeProd (configuration (b i.val)) p.1 *
          S.wave k (cylinderVacuumEmbedding S b n (Complex.I • lowerSector k i v)) p.2.1 p.2.2 := by
  let V := (cylinderVacuumEmbedding S b n).toContinuousLinearMap
  let T := (rawSectorMap S k).comp V
  let U (i : Fin n) : Osc n →L[ℂ] Lp ℂ 2 ((dm 1).prod (dm k)) := (tensorSectorMap S k (config_valid (b i.val))).comp
    (V.comp (Complex.I • lowerSector k i))
  have hcoe (i : Fin n) (w : Osc n) :
      ⇑(U i w) =ᵐ[(dm 1).prod (dm k)] fun p =>
        modeProd (configuration (b i.val)) p.1 *
          S.wave k (cylinderVacuumEmbedding S b n (Complex.I • lowerSector k i w)) p.2.1 p.2.2 :=
    tensorSectorMap_ae S k (config_valid (b i.val)) (V (Complex.I • lowerSector k i w))
  have hsum (w : Osc n) :
      ⇑((∑ i, U i) w) =ᵐ[(dm 1).prod (dm k)] fun p =>
        ∑ i, modeProd (configuration (b i.val)) p.1 *
          S.wave k (cylinderVacuumEmbedding S b n (Complex.I • lowerSector k i w)) p.2.1 p.2.2 := by
    rw [sum_apply]
    exact (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum (fun i _ => hcoe i w)).trans
      (EventuallyEq.of_eq (funext fun p => Finset.sum_apply p _ _)))
  have he : T = ∑ i, U i := onTotal (coordinateChar_total n) fun a => by
    let w : Osc n := coordinateTest ⟨gaussChar a, gaussBB a⟩
    let f : H.E := fockTest S b ⟨gaussChar a, gaussBB a⟩
    have hw : V w = f := cylinderVacuumEmbedding_test S b _
    have hrow (i : Fin n) : S.wave k (V (Complex.I • lowerSector k i w))
        =ᵐ[volume] (a i : ℂ) • S.wave k f := by
      have hi : Complex.I * (-Complex.I * (a i : ℂ)) = (a i : ℂ) := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      change S.wave k (V (Complex.I • lowerSector k i
        (coordinateTest ⟨gaussChar a, gaussBB a⟩))) =ᵐ[volume] _
      rw [lowerSector_char, smul_smul, hi]
      let z : Osc n := (ordinarySpectrum n).bounded (occupationInd k)
        (show (oscillatorSpace n).E from w)
      change S.wave k (V ((a i : ℂ) • z)) =ᵐ[volume] _
      rw [V.map_smul, ← hw]
      exact (S.wave_smul k _ _).trans
        ((cylinder_number_wave S b hbar k w).const_smul _)
    have hrows : ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k), ∀ i : Fin n,
        S.wave k (V (Complex.I • lowerSector k i w)) p.2.1 p.2.2 =
          (a i : ℂ) * S.wave k f p.2.1 p.2.2 := by
      rw [ae_all_iff]
      intro i
      exact (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (hrow i))).mono fun p hp => congrFun hp p.2.2
    change T w = (∑ i, U i) w
    apply Lp.ext
    refine (rawSectorMap_ae S k (V w)).trans (EventuallyEq.trans ?_ (hsum w).symm)
    rw [hw]
    filter_upwards [raw_test_ae S b k a, Measure.quasiMeasurePreserving_fst.ae (assemble_mode b a),
      hrows] with p hr ha hs
    rw [hr, ha, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = modeProd (configuration (b i.val)) p.1 * ((a i : ℂ) * S.wave k f p.2.1 p.2.2) := by
        change (a i : ℂ) * modeProd (configuration (b i.val)) p.1 * S.wave k f p.2.1 p.2.2 = _
        ring
      _ = _ := congrArg (modeProd (configuration (b i.val)) p.1 * ·) (hs i).symm
  exact (rawSectorMap_ae S k (V v)).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun A : Osc n →L[ℂ] Lp ℂ 2 ((dm 1).prod (dm k)) =>
      ⇑(A v)) he)).trans (hsum v))

/-- The weighted calculation can use this row equality before imposing
any one-body moment condition. -/
theorem cylinderRemoval_schwartz (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (k : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k),
      raw (S.wave (1 + k) (cylinderVacuumEmbedding S b n (coordL2 f))) p.1 p.2 =
        ∑ i : Fin n, modeProd (configuration (b i.val)) p.1 *
          S.wave k (cylinderVacuumEmbedding S b n (Complex.I • normalizedLower i f)) p.2.1 p.2.2 := by
  have h (i : Fin n) : S.wave k (cylinderVacuumEmbedding S b n
        (Complex.I • lowerSector k i (coordL2 f))) =ᵐ[volume]
      S.wave k (cylinderVacuumEmbedding S b n (Complex.I • normalizedLower i f)) := by
    rw [lowerSector_schwartz, ← map_smul]
    exact cylinder_number_wave S b hbar k _
  have hrows : ∀ᵐ p : Modes 1 × Modes k ∂(dm 1).prod (dm k), ∀ i : Fin n,
      S.wave k (cylinderVacuumEmbedding S b n (Complex.I • lowerSector k i (coordL2 f))) p.2.1 p.2.2 =
        S.wave k (cylinderVacuumEmbedding S b n (Complex.I • normalizedLower i f)) p.2.1 p.2.2 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (h i))).mono fun p hp => congrFun hp p.2.2
  filter_upwards [cylinderRemoval_bounded S b hbar k (coordL2 f), hrows] with p hp hs
  rw [hp]
  exact Finset.sum_congr rfl fun i _ => by rw [hs i]

end QG.Scalar.Laboratory
