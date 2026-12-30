import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
import QG.Boson.AmpSpace

/-! An energy estimate for a perturbation of the grazing spectrum. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 2000000

open private slotTail_decay slotTailBranch slotTailBranch_continuous slotTailBranch_bound
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private exteriorDensity exteriorDensity_nonneg exteriorDensity_sq_shift_integrable
  exteriorDensity_sq_integral from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

private theorem spectrumRepair_norm_sq (f : Amp) : normAmp f ^ 2 = ∫ k, ScalarModel.sq f k := by
  have h : (pairAmp f f).re = ∫ k, ScalarModel.sq f k := by
    simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re]
  rw [normAmp, h]
  exact Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem spectrumRepair_frame_norm {f : Amp} {F : RealFrameAmbient}
    (hF : frameRep F =ᵐ[volume] f) : ‖F‖ = normAmp f := by
  have hPair : ⟪F,F⟫_ℂ = pairAmp f f := by
    rw [← realFrame_pair_congr hF hF]
    simp only [frameRep, pairAmp, L2.inner_def, PiLp.inner_apply, RCLike.inner_apply']
  rw [normAmp, ← hPair, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

private theorem spectrumRepair_norm_add {f g : Amp}
    (hf : ∀ a, MemLp (fun k => f k a) 2 volume)
    (hg : ∀ a, MemLp (fun k => g k a) 2 volume) :
    normAmp (f + g) ≤ normAmp f + normAmp g := by
  have hPack (u : Amp) (hu : ∀ a, MemLp (fun k => u k a) 2 volume) :
      MemLp (packFrame u) 2 volume :=
    (EuclideanSpace.equiv Component ℂ).symm.toContinuousLinearMap.comp_memLp' (MemLp.of_eval hu)
  let F := (hPack f hf).toLp (packFrame f)
  let G := (hPack g hg).toLp (packFrame g)
  have hF : frameRep F =ᵐ[volume] f := by
    filter_upwards [(hPack f hf).coeFn_toLp] with k hk
    exact congrArg WithLp.ofLp hk
  have hG : frameRep G =ᵐ[volume] g := by
    filter_upwards [(hPack g hg).coeFn_toLp] with k hk
    exact congrArg WithLp.ofLp hk
  rw [← spectrumRepair_frame_norm ((frameRep_add F G).trans (hF.add hG)),
    ← spectrumRepair_frame_norm hF, ← spectrumRepair_frame_norm hG]
  exact norm_add_le F G

private theorem spectrumRepair_mate_memLp {f : Amp} {a : Component}
    (hf : MemLp (fun k => f k a) 2 volume) : MemLp (fun k => realMate f k a) 2 volume :=
  (hf.comp_measurePreserving (Measure.measurePreserving_neg volume)).star

private theorem spectrumRepair_energy_add_mate (c : Constants) (f g : Amp) :
    toEnergy c (f + realMate g) = toEnergy c f + realMate (toEnergy c g) := by
  funext k a
  simp only [toEnergy, weightedAmp, realMate, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    norm_neg, map_mul, Complex.conj_ofReal, mul_add]

private theorem spectrumRepair_spectrum_sub (N q : ℕ) (K : ℝ) (y p : Space3)
    (F G : Axis → Axis → 𝓢(Space3, ℂ)) :
    pilotGrazingSpectrum N q K y p F - pilotGrazingSpectrum N q K y p G =
      pilotGrazingSpectrum N q K y p (fun i j => F i j - G i j) := by
  funext k a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · simp only [Pi.sub_apply, pilotGrazingSpectrum, Sum.elim_inl, ← grazingComplexFourier_eq_faceFlat,
      map_sub, sub_apply, mul_sub]
  · simp only [Pi.sub_apply, pilotGrazingSpectrum, Sum.elim_inr, sub_zero]

/-- Retain the scale factor from the integral of the shifted exterior density. -/
private theorem spectrumRepair_energy_scaled (c : Constants) {U : Set 𝓢(Space3, ℂ)}
    (hU : IsCompact U) :
    ∃ C ≥ (0:ℝ), ∀ (N q : ℕ) {K : ℝ}, 1 ≤ Real.sqrt K →
    ∀ y p : Space3, ‖p‖ ≤ 2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) → ∀ b : ℂ,
    let A := toEnergy c (pilotGrazingSpectrum N q K y p (fun i j => b • H i j))
    (∀ a, MemLp (fun k => A k a) 2 volume) ∧ normAmp A ≤ C * ((N:ℝ)^q * ‖b‖) * Real.sqrt ((Real.sqrt K)⁻¹) := by
  obtain ⟨D, hD, hDecay⟩ := slotTail_decay hU 3
  let I := ∫ z, exteriorDensity z^2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let C₀ := Real.sqrt c.hbar * (2 * D)
  let C := Real.sqrt ((Fintype.card Component : ℝ) * I * C₀^2)
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro N q K hl y p hp H hH b A
  let l := Real.sqrt K
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hK : 0 ≤ K := by
    by_contra! h
    have hh := Real.sqrt_eq_zero_of_nonpos h.le
    linarith only [hl, hh]
  let ξ := K • p
  have hξ : ‖ξ‖ ≤ 2*l^2 := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_of_nonneg hK, Real.sq_sqrt hK, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp hK
  let T := (N:ℝ)^q * ‖b‖
  let M := C₀ * T * l⁻¹^2
  let r (k : Space3) := exteriorDensity (l⁻¹ • (k-ξ))
  have hApply (k : Space3) (i j : Axis) : A k (tt i j) =
      (Real.sqrt c.hbar:ℂ) * (b * ((Real.sqrt ‖k‖:ℂ) * slotTailBranch l N q y ξ (H i j) k)) := by
    simp only [A, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      pilotGrazingSpectrum, tt, Sum.elim_inl, ← grazingComplexFourier_eq_faceFlat, map_smul,
      smul_apply, Real.sqrt_mul c.quantum.le, Complex.ofReal_mul, slotTailBranch, l, ξ]
    ring
  have hContinuous (a : Component) : Continuous fun k => A k a := by
    rcases a with ⟨i,j⟩ | ⟨⟩
    · change Continuous fun k => A k (tt i j)
      simp_rw [hApply]
      exact continuous_const.mul (continuous_const.mul
        ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).mul
          (slotTailBranch_continuous l N q y ξ (H i j))))
    · change Continuous fun k => A k sc
      simpa only [A, toEnergy, weightedAmp, pilotGrazingSpectrum, sc, Sum.elim_inr,
        Pi.smul_apply, smul_zero] using (continuous_const : Continuous fun _ : Space3 => (0:ℂ))
  let P (k : Space3) := M^2 * r k^2
  have hP : Integrable P :=
    (exteriorDensity_sq_shift_integrable ξ (inv_pos.mpr hl₀)).const_mul _
  have hPoint (k : Space3) (a : Component) : ‖A k a‖^2 ≤ P k := by
    rcases a with ⟨i,j⟩ | ⟨⟩
    · have hBound := slotTailBranch_bound hl hD (c := 1) zero_le_one le_rfl
        N q 0 y ξ k hξ (H i j) (hDecay _ (hH i j)) (fun _ => by simp only [pow_zero, le_refl])
      have hBound' : Real.sqrt ‖k‖ * ‖slotTailBranch l N q y ξ (H i j) k‖ ≤
          (2*D) * (N:ℝ)^q * l⁻¹^2 * r k := by
        simpa only [one_mul, mul_one, pow_zero, div_one] using hBound
      change ‖A k (tt i j)‖^2 ≤ M^2 * r k^2
      rw [← mul_pow]
      rw [hApply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg c.hbar), Real.norm_of_nonneg (Real.sqrt_nonneg ‖k‖)]
      apply pow_le_pow_left₀ (by positivity) _ 2
      calc
        _ ≤ Real.sqrt c.hbar * (‖b‖ * ((2*D) * (N:ℝ)^q * l⁻¹^2 * r k)) := by
          gcongr
        _ = M * r k := by dsimp only [M, C₀, T]; ring
    · change ‖A k sc‖^2 ≤ P k
      simp only [A, toEnergy, weightedAmp, pilotGrazingSpectrum, sc, Sum.elim_inr, Pi.smul_apply,
        smul_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      dsimp only [P]
      positivity
  have hInt (a : Component) : Integrable (fun k => ‖A k a‖^2) :=
    hP.mono' ((hContinuous a).norm.pow 2).aestronglyMeasurable (.of_forall fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint k a)
  refine ⟨fun a => (memLp_two_iff_integrable_sq_norm
    (hContinuous a).aestronglyMeasurable).2 (hInt a), ?_⟩
  have hPI : (∫ k, P k) = I*C₀^2*T^2*l⁻¹ := by
    dsimp only [P, r]
    rw [integral_const_mul, exteriorDensity_sq_integral ξ (inv_pos.mpr hl₀)]
    change M^2 * (((l⁻¹)^3)⁻¹ * I) = _
    dsimp only [M]
    field_simp
  apply le_of_sq_le_sq _ (by dsimp only [C, T]; positivity)
  rw [spectrumRepair_norm_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hl₀.le)]
  change (∫ k, ScalarModel.sq A k) ≤ C^2*T^2*l⁻¹
  rw [show C^2 = (Fintype.card Component : ℝ) * I * C₀^2 from Real.sq_sqrt (by positivity)]
  calc
    _ = ∑ a : Component, ∫ k, ‖A k a‖^2 := integral_finsetSum _ fun a _ => hInt a
    _ ≤ ∑ _ : Component, I*C₀^2*T^2*l⁻¹ :=
      Finset.sum_le_sum fun a _ => (integral_mono (hInt a) hP (fun k => hPoint k a)).trans_eq hPI
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem spectrumRepair_energy (c : Constants) {U : Set 𝓢(Space3, ℂ)}
    (hU : IsCompact U) :
    ∃ C ≥ (0:ℝ), ∀ (N q : ℕ) {K : ℝ}, 1 ≤ Real.sqrt K →
    ∀ y p : Space3, ‖p‖ ≤ 2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) → ∀ b : ℂ,
    let A := toEnergy c (pilotGrazingSpectrum N q K y p (fun i j => b • H i j))
    (∀ a, MemLp (fun k => A k a) 2 volume) ∧ normAmp A ≤ C * ((N:ℝ)^q * ‖b‖) := by
  obtain ⟨C, hC, hScaled⟩ := spectrumRepair_energy_scaled c hU
  refine ⟨C, hC, ?_⟩
  intro N q K hl y p hp H hH b
  obtain ⟨hMem, hBound⟩ := hScaled N q hl y p hp H hH b
  have hFactor : Real.sqrt ((Real.sqrt K)⁻¹) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ hl)
  exact ⟨hMem, hBound.trans (mul_le_of_le_one_right (by positivity) hFactor)⟩

private theorem spectrumRepair_compare (c : Constants) (N q : ℕ) {K : ℝ}
    (hl : 1 ≤ Real.sqrt K) (y p : Space3) (hp : ‖p‖ ≤ 2)
    (H H' W : Bool → Axis → Axis → 𝓢(Space3, ℂ)) (b : ℂ)
    (hDiff : ∀ s i j, H s i j - H' s i j = b • W s i j)
    (J : ℝ) (hE : ∀ s : Bool,
      let E := toEnergy c (pilotGrazingSpectrum N q K y p (fun i j => b • W s i j))
      (∀ a, MemLp (fun k => E k a) 2 volume) ∧ normAmp E ≤ J)
    (v : Amp) (hv : Amplitude v) :
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    let m' := fun s => pilotGrazingSpectrum N q K y p (H' s)
    normAmp (v - toEnergy c (m' false + realMate (m' true))) ≤
      normAmp (v - toEnergy c (m false + realMate (m true))) + (J + J) := by
  intro m m'
  let E (s : Bool) := toEnergy c (pilotGrazingSpectrum N q K y p (fun i j => b • W s i j))
  have hOld (s : Bool) (a : Component) : MemLp (fun k => toEnergy c (m s) k a) 2 volume := by
    let f (d : Axis × Axis) := H s d.1 d.2
    obtain ⟨_, _, bound⟩ := spectrumRepair_energy c (Set.finite_range f).isCompact
    have h := (bound N q hl y p hp (H s) (fun i j => ⟨(i,j), rfl⟩) 1).1 a
    simpa only [m, one_smul] using h
  have hBranches (s : Bool) : toEnergy c (m s) - toEnergy c (m' s) = E s := by
    have h : m s - m' s = pilotGrazingSpectrum N q K y p (fun i j => b • W s i j) := by
      change pilotGrazingSpectrum N q K y p (H s) - pilotGrazingSpectrum N q K y p (H' s) = _
      rw [spectrumRepair_spectrum_sub N q K y p (H s) (H' s)]
      simp only [hDiff]
    change _ = toEnergy c (pilotGrazingSpectrum N q K y p (fun i j => b • W s i j))
    rw [← h]
    funext k a
    simp only [toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
  have hError : toEnergy c (m false + realMate (m true)) -
      toEnergy c (m' false + realMate (m' true)) = E false + realMate (E true) := by
    rw [spectrumRepair_energy_add_mate, spectrumRepair_energy_add_mate,
      ← hBranches false, ← hBranches true]
    funext k a
    simp only [Pi.add_apply, Pi.sub_apply, realMate, map_sub]
    ring
  let A := v - toEnergy c (m false + realMate (m true))
  let B := E false + realMate (E true)
  have hA (a : Component) : MemLp (fun k => A k a) 2 volume := by
    dsimp only [A]
    rw [spectrumRepair_energy_add_mate]
    exact (hv.1 a).sub ((hOld false a).add (spectrumRepair_mate_memLp (hOld true a)))
  have hMate (a : Component) : MemLp (fun k => realMate (E true) k a) 2 volume :=
    spectrumRepair_mate_memLp ((hE true).1 a)
  have hB (a : Component) : MemLp (fun k => B k a) 2 volume := ((hE false).1 a).add (hMate a)
  have hBn : normAmp B ≤ J + J := by
    have h := spectrumRepair_norm_add (hE false).1 hMate
    rw [show normAmp (realMate (E true)) = normAmp (E true) from by
      rw [normAmp, mate_pair, Complex.conj_re, ← normAmp]] at h
    exact h.trans (add_le_add (hE false).2 (hE true).2)
  have hFinal : v - toEnergy c (m' false + realMate (m' true)) = A + B := by
    change _ = A + (E false + realMate (E true))
    rw [← hError]
    dsimp only [A]
    abel
  calc
    _ = normAmp (A+B) := congrArg normAmp hFinal
    _ ≤ normAmp A + normAmp B := spectrumRepair_norm_add hA hB
    _ ≤ _ := add_le_add_right hBn _

theorem pilotGrazingSpectrum_repair (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℝ, (N:ℝ)^2 ≤ K → Real.sqrt K ≤ (N:ℝ)^2 →
    (N:ℝ)^(1/8:ℝ) ≤ Real.sqrt K*(N:ℝ)⁻¹ →
    ∀ y p : Space3, ‖p‖ ≤ 2 →
    ∀ H H' W : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, W s i j ∈ U) →
    (∀ s i j, H s i j - H' s i j =
        (((Real.sqrt K:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^(8*(q+16)) • W s i j) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    let m' := fun s => pilotGrazingSpectrum N q K y p (H' s)
    ∀ v : Amp, Amplitude v →
      normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^9 →
      normAmp (v - toEnergy c (m' false + realMate (m' true))) ≤ ((N:ℝ)⁻¹)^8 := by
  obtain ⟨C, hC, hEnergy⟩ := spectrumRepair_energy c hU
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 2 (2*C))
  filter_upwards [eventually_ge_atTop n₀] with N hN
  intro K hK _hKUpper hScale y p hp H H' W hW hDiff m m' v hv hvNear
  let n : ℝ := N
  let l := Real.sqrt K
  let b : ℂ := (((l:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^(8*(q+16))
  let r := n⁻¹
  have hn : max 2 (2*C) ≤ n := hn₀.le.trans (Nat.cast_le.mpr hN)
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn₀ : 0 < n := (by norm_num : (0:ℝ) < 2).trans_le hn₂
  have hl : 1 ≤ l := by
    have hnl : n ≤ l := by
      rw [← Real.sqrt_sq hn₀.le]
      exact Real.sqrt_le_sqrt hK
    exact (by norm_num : (1:ℝ) ≤ 2).trans (hn₂.trans hnl)
  have hbPow : n^(q+16) ≤ (l*n⁻¹)^(8*(q+16)) := by
    calc
      _ = (n^(1/8:ℝ))^(8*(q+16)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hn₀.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hn₀.le _) hScale _
  have hb : ‖b‖ ≤ n⁻¹^(q+16) := by
    have hbVal : ‖b‖ = ((l*n⁻¹)⁻¹)^(8*(q+16)) := by
      dsimp only [b]
      rw [norm_pow, norm_inv, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ l from Real.sqrt_nonneg K), Real.norm_of_nonneg hn₀.le]
    rw [hbVal, inv_pow (l*n⁻¹), inv_pow n]
    exact inv_anti₀ (pow_pos hn₀ _) hbPow
  have hPrice : n^q * ‖b‖ ≤ r^16 := by
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hn₀.le _)).trans_eq ?_
    rw [pow_add, ← mul_assoc, inv_pow n q, mul_inv_cancel₀ (pow_ne_zero _ hn₀.ne'), one_mul]
  have hE (s : Bool) :
      let E := toEnergy c (pilotGrazingSpectrum N q K y p (fun i j => b • W s i j))
      (∀ a, MemLp (fun k => E k a) 2 volume) ∧ normAmp E ≤ C * r^16 := by
    obtain ⟨hMem, hBound⟩ := hEnergy N q hl y p hp (W s) (hW s) b
    exact ⟨hMem, hBound.trans (mul_le_mul_of_nonneg_left hPrice hC)⟩
  have hCompare := spectrumRepair_compare c N q hl y p hp H H' W b hDiff _ hE v hv
  have hr : 0 ≤ r := inv_nonneg.mpr hn₀.le
  have hr₂ : r ≤ 1/2 := by
    simpa only [r, inv_eq_one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) hn₂
  have hCr : (2*C)*r ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn) hr).trans_eq (mul_inv_cancel₀ hn₀.ne')
  have hRes : C*r^16 + C*r^16 ≤ r^9 := by
    calc
      _ = (2*C)*r^16 := by ring
      _ ≤ (2*C)*r^10 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr (hr₂.trans (by norm_num)) (by decide)) (by positivity)
      _ = ((2*C)*r)*r^9 := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hCr
  calc
    _ ≤ _ := hCompare
    _ ≤ r^9 + r^9 := add_le_add hvNear hRes
    _ = r^8 * (2*r) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith only [hr₂])

/-- At \(N=t^{32}\), a repair of order at least \(8d+28\) leaves at most
half of the \(N^{-d}\) ordinary energy budget. -/
theorem pilotGrazingRepairEnergy (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (k d : ℕ) (hk : 8*d+28 ≤ k) :
    ∀ᶠ t : ℝ in atTop, ∀ (N : ℕ), (N:ℝ) = t^32 →
    ∀ {K : ℝ}, t^36 ≤ Real.sqrt K →
    ∀ y p : Space3, ‖p‖ ≤ 2 →
    ∀ H H' W : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, W s i j ∈ U) →
    (∀ s i j, H s i j - H' s i j =
        (((Real.sqrt K:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^k • W s i j) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    let m' := fun s => pilotGrazingSpectrum N 4 K y p (H' s)
    ∀ v : Amp, Amplitude v →
      normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^(d+1) →
      normAmp (v - toEnergy c (m' false + realMate (m' true))) ≤ ((N:ℝ)⁻¹)^d / 2 := by
  obtain ⟨C, hC, hEnergy⟩ := spectrumRepair_energy_scaled c hU
  filter_upwards [eventually_ge_atTop (max 4 (2*C))] with t ht
  intro N hn K hScale y p hp H H' W hW hDiff m m' v hv hvNear
  let n : ℝ := N
  let l := Real.sqrt K
  let r := t⁻¹
  let b : ℂ := (((l:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^k
  have ht₄ : 4 ≤ t := (le_max_left _ _).trans ht
  have ht₀ : 0 < t := (by norm_num : (0:ℝ) < 4).trans_le ht₄
  have ht₁ : 1 ≤ t := (by norm_num : (1:ℝ) ≤ 4).trans ht₄
  have hn₀ : 0 < n := by
    change 0 < (N:ℝ)
    rw [hn]
    exact pow_pos ht₀ 32
  have hl : 1 ≤ l := (one_le_pow₀ ht₁).trans hScale
  have hr : 0 ≤ r := inv_nonneg.mpr ht₀.le
  have hr₄ : r ≤ 1/4 := by
    simpa only [r, inv_eq_one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 4) ht₄
  have hr₁ : r ≤ 1 := hr₄.trans (by norm_num)
  have hRatio : t^4 ≤ l*n⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hn₀).mpr
    change t^4 * (N:ℝ) ≤ l
    rw [hn, ← pow_add]
    exact hScale
  have hb : ‖b‖ ≤ r^(32*d+112) := by
    have hbVal : ‖b‖ = ((l*n⁻¹)⁻¹)^k := by
      dsimp only [b]
      rw [norm_pow, norm_inv, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg K), Real.norm_of_nonneg hn₀.le]
    calc
      _ ≤ ((t^4)⁻¹)^k := by
        rw [hbVal]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (pow_pos ht₀ 4) hRatio) _
      _ = r^(4*k) := by rw [← inv_pow t 4, ← pow_mul r]
      _ ≤ _ := pow_le_pow_of_le_one hr hr₁ (by omega)
  have hSpread : Real.sqrt (l⁻¹) ≤ r^18 := by
    calc
      _ ≤ Real.sqrt ((t^36)⁻¹) := Real.sqrt_le_sqrt (inv_anti₀ (pow_pos ht₀ _) hScale)
      _ = _ := by rw [Real.sqrt_inv, show (36 : ℕ) = 18*2 by decide, pow_mul,
        Real.sqrt_sq (pow_nonneg ht₀.le _), inv_pow]
  have hPrice : n^4 * ‖b‖ * Real.sqrt (l⁻¹) ≤ r^(32*d+2) := by
    calc
      _ ≤ n^4 * r^(32*d+112) * r^18 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hSpread (by positivity) (by positivity)
      _ = (t^32)^4 * r^(128+(32*d+2)) := by
        change (N:ℝ)^4 * r^(32*d+112) * r^18 = _
        rw [hn, mul_assoc, ← pow_add, show 32*d+112+18 = 128+(32*d+2) by omega]
      _ = _ := by
        rw [← pow_mul, pow_add, ← mul_assoc]
        change t^128 * (t⁻¹)^128 * r^(32*d+2) = r^(32*d+2)
        rw [inv_pow t 128, mul_inv_cancel₀ (pow_ne_zero _ ht₀.ne'), one_mul]
  have hE (s : Bool) :
      let E := toEnergy c (pilotGrazingSpectrum N 4 K y p (fun i j => b • W s i j))
      (∀ a, MemLp (fun k => E k a) 2 volume) ∧ normAmp E ≤ C * r^(32*d+2) := by
    obtain ⟨hMem, hBound⟩ := hEnergy N 4 hl y p hp (W s) (hW s) b
    exact ⟨hMem, hBound.trans ((mul_assoc _ _ _).le.trans
      (mul_le_mul_of_nonneg_left hPrice hC))⟩
  have hCompare := spectrumRepair_compare c N 4 hl y p hp H H' W b hDiff _ hE v hv
  have hCr : (2*C)*r ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ht) hr).trans_eq (mul_inv_cancel₀ ht₀.ne')
  have hRes : C*r^(32*d+2) + C*r^(32*d+2) ≤ r^(32*d+1) := by
    calc
      _ = (2*C)*r^(32*d+2) := by ring
      _ = ((2*C)*r)*r^(32*d+1) := by
        rw [show 32*d+2 = 1+(32*d+1) by omega, pow_add, pow_one, ← mul_assoc (2*C) r]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hCr
  have hNear : normAmp (v - toEnergy c (m false + realMate (m true))) ≤ r^(32*d+1) := by
    refine hvNear.trans ?_
    rw [hn, ← inv_pow t 32, ← pow_mul r]
    exact pow_le_pow_of_le_one hr hr₁ (by omega)
  calc
    _ ≤ _ := hCompare
    _ ≤ r^(32*d+1) + r^(32*d+1) := add_le_add hNear hRes
    _ = r^(32*d) * (2*r) := by rw [pow_succ r (32*d)]; ring
    _ ≤ r^(32*d) * (1/2) := mul_le_mul_of_nonneg_left (by linarith only [hr₄]) (by positivity)
    _ = _ := by rw [hn, ← inv_pow t 32, ← pow_mul r, one_div, ← div_eq_mul_inv]

/-- At \(N=t^{32}\), the scale lower bound makes the order-93 repair small enough
for the \(N^{-8}\) ordinary energy estimate. -/
theorem pilotGrazingSharpEnergy (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∀ᶠ t : ℝ in atTop, ∀ (N : ℕ), (N:ℝ) = t^32 →
    ∀ {K : ℝ}, t^36 ≤ Real.sqrt K →
    ∀ y p : Space3, ‖p‖ ≤ 2 →
    ∀ H H' W : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, W s i j ∈ U) →
    (∀ s i j, H s i j - H' s i j =
        (((Real.sqrt K:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^93 • W s i j) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    let m' := fun s => pilotGrazingSpectrum N 4 K y p (H' s)
    ∀ v : Amp, Amplitude v →
      normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^9 →
      normAmp (v - toEnergy c (m' false + realMate (m' true))) ≤ ((N:ℝ)⁻¹)^8 := by
  filter_upwards [pilotGrazingRepairEnergy c hU 93 8 (by decide)] with t ht
  intro N hn K hScale y p hp H H' W hW hDiff m m' v hv hvNear
  exact (ht N hn hScale y p hp H H' W hW hDiff v hv hvNear).trans
    (div_le_self (by positivity) (by norm_num))

end QG.Scalar.Measurements.Stations
