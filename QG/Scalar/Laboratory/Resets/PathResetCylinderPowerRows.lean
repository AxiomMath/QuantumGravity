import QG.Scalar.Laboratory.Resets.PathResetJointPowerRows
import QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy

/-! Weighted single-mode synthesis and exact cylinder lowering rows
control the ordinary joint moment of an arbitrary cylinder column. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Oscillator Approximation Recognition Spectral

open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private lowerSector lowerSector_coeff occupationGrid occupationInd occupationIndBB
  from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private cylinderRemoval_bounded from QG.Scalar.Laboratory.Resets.CylinderRemoval
open private rawMem from QG.Scalar.Laboratory.Resets.FockRawLp
open private ordinarySpectrum cylinderNumber_bounded from QG.Scalar.Laboratory.Resets.CylinderNumberTransport

variable {H : Hilbert} {n : ℕ}

private theorem lowerSector_fixed (k : ℕ) (i : Fin n) (u : (oscillatorSpace n).E) :
    (ordinarySpectrum n).bounded (occupationInd k) (lowerSector k i u) = lowerSector k i u := by
  let B := occupationGrid n
  let v := lowerSector k i u
  apply B.repr.injective
  apply Subtype.ext
  funext q
  simp only [B, HilbertBasis.repr_apply_apply]
  have h := (basisDiagonal B (fun a => (level a : ℝ))).boundedCoeff (occupationIndBB k) v q
  change ⟪B q, (ordinarySpectrum n).bounded (occupationInd k) v⟫_ℂ =
    occupationInd k (level q : ℝ) * ⟪B q, v⟫_ℂ at h
  change ⟪B q, (ordinarySpectrum n).bounded (occupationInd k) v⟫_ℂ = ⟪B q, v⟫_ℂ
  rw [h]
  change occupationInd k (level q : ℝ) * ⟪occupationGrid n q, lowerSector k i u⟫_ℂ =
    ⟪occupationGrid n q, lowerSector k i u⟫_ℂ
  rw [lowerSector_coeff]
  by_cases hq : level q = k
  · simp [occupationInd, ind, hq]
  · simp [hq]

private theorem lowerSector_physical_inner (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (u : (oscillatorSpace n).E) (k : ℕ) (i j : Fin n) :
    let V := cylinderVacuumEmbedding S b n
    let z (i : Fin n) := V (Complex.I • lowerSector k i u)
    sectorInner (S.wave k (z i)) (S.wave k (z j)) =
      ⟪lowerSector k i u, lowerSector k j u⟫_ℂ := by
  intro V z
  have hfix (i : Fin n) : (S.fock hbar).number.P {(k : ℝ)} (z i) = z i := by
    rw [← boundedInd _ (measurableSet_singleton _)]
    change (S.fock hbar).number.bounded (occupationInd k) (V (Complex.I • lowerSector k i u)) = _
    have h := cylinderNumber_bounded S b hbar (occupationIndBB k)
      (Complex.I • (show Osc n from lowerSector k i u))
    refine h.trans (congrArg (fun a : Osc n => V a) ?_)
    exact ((ordinarySpectrum n).bounded (occupationInd k)).map_smul _ _ |>.trans
      (congrArg (fun a : (oscillatorSpace n).E => Complex.I • a) (lowerSector_fixed k i u))
  have hz (l : ℕ) (hl : l ≠ k) :
      S.wave l (z i) =ᵐ[volume] 0 := by
    have h := ShellObservable.number.spectral_event S {(k : ℝ)} (measurableSet_singleton _) l (z i)
    change S.wave l ((S.fock hbar).number.P {(k : ℝ)} (z i)) =ᵐ[volume] _ at h
    rw [hfix] at h
    have hne : (l : ℝ) ≠ (k : ℝ) := by exact_mod_cast hl
    exact h.mono fun p hp => by simpa [ShellObservable.number, hne] using hp
  have he : sectorInner (S.wave k (z i)) (S.wave k (z j)) = ⟪z i, z j⟫_ℂ := by
    rw [← (S.inner (z i) (z j)).tsum_eq, tsum_eq_single k]
    intro l hl
    rw [sectorInner_congr (hz l hl) EventuallyEq.rfl]
    simp [sectorInner]
  rw [he]
  change ⟪V (Complex.I • (show Osc n from lowerSector k i u)),
    V (Complex.I • (show Osc n from lowerSector k j u))⟫_ℂ = _
  rw [V.inner_map_map, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rfl

set_option maxHeartbeats 1400000 in
/-- A diagonal one-particle synthesis bound controls the true joint
moment of a white-cylinder vector. The occupation-dependent lowering
rows keep their original physical normalization. -/
theorem pathReset_cylinderJointPower_le_lowerRows {H : Hilbert} (S : Sectors H)
    {n : ℕ} (d : ℕ) (b : WhiteBasis) (W : Fin n → ℝ) {hbar C : ℝ} (hh : 0 < hbar)
    (_hC : 0 ≤ C)
    (hSynthesis : ∀ z : Fin n → ℂ,
      (∫⁻ p : Modes 1, ENNReal.ofReal (((1 + hbar * ‖p.1 0‖)^d)^2) *
        ENNReal.ofReal (‖∑ i : Fin n, modeProd (configuration (b i.val)) p * z i‖^2) ∂dm 1) ≤
        ENNReal.ofReal C * ∑ i : Fin n, ENNReal.ofReal ((W i^d)^2) * ENNReal.ofReal (‖z i‖^2))
    (u : (oscillatorSpace n).E) :
    let V := cylinderVacuumEmbedding S b n
    let E := S.jointEnergy hbar 1
    (∫⁻ a, ENNReal.ofReal ((1 + max a 0)^(2 * (d : ℝ))) ∂E.law (V u)) ≤
      ENNReal.ofReal (‖u‖^2) + ENNReal.ofReal C *
        (∑' k : ℕ, ENNReal.ofReal (((k : ℝ)+2)^(2*d)) *
          ∑ i : Fin n, ENNReal.ofReal ((W i^d)^2) * ENNReal.ofReal (‖lowerSector k i u‖^2)) := by
  intro V E
  have hv : ‖V u‖ = ‖u‖ := V.norm_map _
  refine (pathReset_jointPower_le_rows S hh.le d (V u)).trans ?_
  rw [hv]
  refine add_le_add le_rfl ?_
  let a (p : Modes 1) := ENNReal.ofReal (((1 + hbar * ‖p.1 0‖)^d)^2)
  let z (k : ℕ) (i : Fin n) := V (Complex.I • lowerSector k i u)
  let y (k : ℕ) (i : Fin n) (p : Modes k) := S.wave k (z k i) p.1 p.2
  let B (i : Fin n) := ENNReal.ofReal ((W i^d)^2)
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hrow (k : ℕ) :
      (∫⁻ p : Modes 1 × Modes k, a p.1 *
        ENNReal.ofReal (‖raw (S.wave (1+k) (V u)) p.1 p.2‖^2) ∂(dm 1).prod (dm k)) ≤
        ENNReal.ofReal C * ∑ i : Fin n, B i * ENNReal.ofReal (‖lowerSector k i u‖^2) := by
    let F (p : Modes 1 × Modes k) :=
      a p.1 * ENNReal.ofReal (‖raw (S.wave (1+k) (V u)) p.1 p.2‖^2)
    let G (p : Modes 1 × Modes k) := a p.1 *
      ENNReal.ofReal (‖∑ i : Fin n, modeProd (configuration (b i.val)) p.1 * y k i p.2‖^2)
    have hF : AEMeasurable F ((dm 1).prod (dm k)) :=
      (ha.comp measurable_fst).aemeasurable.mul
        (((rawMem S k (V u)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
    have hFG : F =ᵐ[(dm 1).prod (dm k)] G := by
      filter_upwards [cylinderRemoval_bounded S b hbar k u] with p hp
      exact congrArg (fun s : ℂ => a p.1 * ENNReal.ofReal (‖s‖^2)) hp
    have hy (i : Fin n) : AEMeasurable (fun p : Modes k => ENNReal.ofReal (‖y k i p‖^2)) (dm k) :=
      (((sector_memLp (S.valid k (z k i))).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
    have hyNorm (i : Fin n) :
        (∫⁻ p : Modes k, ENNReal.ofReal (‖y k i p‖^2) ∂dm k) =
          ENNReal.ofReal (‖lowerSector k i u‖^2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((sector_memLp (S.valid k (z k i))).integrable_norm_pow (by decide))
        (ae_of_all _ fun _ => sq_nonneg _), sector_integral_sq (S.valid k (z k i)),
        show sectorInner (S.wave k (z k i)) (S.wave k (z k i)) = _ from
          lowerSector_physical_inner S b hbar u k i i, norm_sq_eq_re_inner (𝕜 := ℂ)]
      rfl
    change (∫⁻ p, F p ∂(dm 1).prod (dm k)) ≤ _
    rw [lintegral_congr_ae hFG, lintegral_prod_symm _ (hF.congr hFG)]
    calc
      _ ≤ ∫⁻ p : Modes k, ENNReal.ofReal C *
            ∑ i : Fin n, B i * ENNReal.ofReal (‖y k i p‖^2) ∂dm k :=
        lintegral_mono fun p => hSynthesis (fun i => y k i p)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ (fun i _ => AEMeasurable.const_mul (hy i) _)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hyNorm]
  unfold pathResetJointPowerRows
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  change ENNReal.ofReal (((k : ℝ)+2)^(2*d)) * (∫⁻ p : Modes 1 × Modes k, a p.1 *
    ENNReal.ofReal (‖raw (S.wave (1+k) (V u)) p.1 p.2‖^2) ∂(dm 1).prod (dm k)) ≤ _
  rw [mul_left_comm (ENNReal.ofReal C)]
  exact mul_le_mul' le_rfl (hrow k)

end QG.Scalar.Laboratory
