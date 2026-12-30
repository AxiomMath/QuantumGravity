import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTablePrice
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledLaboratoryCounts

/-! The installed dyad price on the original laboratory momentum lists. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay Canonical.BH.RegularFlow
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private entryCommutatorValue from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTablePrice

private def anchorRingEmbedding (j : ℕ) : Index j ↪ ℤ where
  toFun := responseCalibrationRingIndex
  inj' := by
    intro a b h
    apply Fin.ext
    dsimp only [responseCalibrationRingIndex] at h
    omega

private theorem retainedRings_map (j : ℕ) :
    (Finset.univ : Finset (Index j)).map (anchorRingEmbedding j) = responseCalibrationRetainedRings j := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht
    exact (responseCalibration_assignedRing a).1
  · intro ht
    have h := Finset.mem_Ico.mp ht
    let w := responseCalibrationWidth j
    have hNat : (0 : ℤ) ≤ t+w := by omega
    have hLt : (t+w).toNat < 2 * Nat.clog 2 (j^128) := by
      have hW : w = Nat.clog 2 (j^128) := responseCalibrationWidth_eq_clog j
      omega
    refine Finset.mem_map.mpr ⟨⟨(t+w).toNat,hLt⟩, Finset.mem_univ _, ?_⟩
    change ((t+w).toNat : ℤ) - w = t
    rw [Int.toNat_of_nonneg hNat, add_sub_cancel_right]

private theorem laboratory_ring_sum {j : ℕ} (f : ℤ → ℝ) :
    (∑ a : Index j, f (responseCalibrationRingIndex a)) =
      ∑ e ∈ responseCalibrationRetainedRings j, f e := by
  rw [← retainedRings_map, Finset.sum_map]
  rfl

private theorem laboratory_ring_filter_sum {j : ℕ} (f : ℤ → ℝ) (A : Finset ℤ)
    (hA : A ⊆ responseCalibrationRetainedRings j) :
    (∑ a : Index j, if responseCalibrationRingIndex a ∈ A then f (responseCalibrationRingIndex a) else 0) =
      ∑ e ∈ A, f e := by
  rw [laboratory_ring_sum (fun t => if t ∈ A then f t else 0), ← Finset.sum_filter]
  congr 1
  ext t
  exact ⟨fun ht => (Finset.mem_filter.mp ht).2, fun ht => Finset.mem_filter.mpr ⟨hA ht, ht⟩⟩

/-- Reindex the divided count budget by the literal dyadic exponents in
the laboratory expression. -/
theorem responseCalibration_tableMain_eq_laboratory {j : ℕ} (hj : 3 ≤ j) (d m : ℕ) (k : Shell m) :
    let r := (2 : ℝ)^d
    let x (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
    let a₀ := ∑ e ∈ responseCalibrationRetainedRings j, calibrationAnnulusWeight e * x e^2
    let c₂ := ∑ e ∈ responseCalibrationRetainedRings j, (2 : ℝ)^e * calibrationAnnulusWeight e * x e^2
    let H := ∑ e ∈ responseCalibrationAnchorRings, x e
    let U := ∑ e ∈ responseCalibrationThirdRings j, Real.sqrt ((2 : ℝ)^e) * x e
    responseCalibrationTableMain r ((responseCalibrationJointCounts j).value m (r • k)) =
      (a₀^2+2*a₀*c₂) * H^2 * U := by
  intro r x a₀ c₂ H U
  let n := (responseCalibrationJointCounts j).value m (r • k)
  have hR (a : Index j) : radius a = (2 : ℝ)^responseCalibrationRingIndex a :=
    (responseCalibration_assignedRing a).2
  have hX (a : Index j) : responseCalibrationOriginalAmplitude a r (n a) =
      x (responseCalibrationRingIndex a) := by
    rw [responseCalibration_countProfile_amplitude a d k, hR]
  have hT : responseCalibrationAnchorRings ⊆ responseCalibrationRetainedRings j :=
    responseCalibration_anchorRings_subset hj
  have hU : responseCalibrationThirdRings j ⊆ responseCalibrationRetainedRings j :=
    Finset.filter_subset _ _
  have hWeight (a : Index j) : min 1 (radius a)⁻¹ =
      calibrationAnnulusWeight (responseCalibrationRingIndex a) := by
    rw [hR]
    rfl
  change responseCalibrationTableMain r n = _
  unfold responseCalibrationTableMain
  dsimp only
  simp_rw [hX, hWeight, hR]
  have ha : (∑ a : Index j, calibrationAnnulusWeight (responseCalibrationRingIndex a) *
        x (responseCalibrationRingIndex a)^2) = a₀ :=
    laboratory_ring_sum (fun e => calibrationAnnulusWeight e * x e^2)
  have hc : (∑ a : Index j, (2 : ℝ)^responseCalibrationRingIndex a *
        (calibrationAnnulusWeight (responseCalibrationRingIndex a) * x (responseCalibrationRingIndex a)^2)) = c₂ := by
    simp_rw [← mul_assoc]
    exact laboratory_ring_sum (fun e => (2 : ℝ)^e * calibrationAnnulusWeight e * x e^2)
  rw [ha, hc, laboratory_ring_filter_sum x _ hT,
    laboratory_ring_filter_sum (fun e => Real.sqrt ((2 : ℝ)^e) * x e) _ hU]

/-- Pay the finite-stage error before multiplication by the literal
squared gate, whose uniform stage bound is the square of j^128. -/
def responseCalibrationTableTolerance (j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ)) / max 1 (((j : ℝ)^128)^2)

theorem responseCalibration_tableTolerance_pos (j : ℕ) :
    0 < responseCalibrationTableTolerance j :=
  div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem responseCalibration_tableMain_nonneg {j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (n : Index j → ℕ) : 0 ≤ responseCalibrationTableMain r n := by
  unfold responseCalibrationTableMain
  dsimp only
  let X (a : Index j) := responseCalibrationOriginalAmplitude a r (n a)
  have hX (a : Index j) : 0 ≤ X a := div_nonneg (Real.sqrt_nonneg _) hr
  have hM (a : Index j) : 0 ≤ min 1 (radius a)⁻¹ * X a^2 :=
    mul_nonneg (le_min zero_le_one (inv_nonneg.mpr (radius_pos a).le)) (sq_nonneg _)
  have hA : 0 ≤ ∑ a, min 1 (radius a)⁻¹ * X a^2 :=
    Finset.sum_nonneg fun a _ => hM a
  have hC : 0 ≤ ∑ a, radius a * (min 1 (radius a)⁻¹ * X a^2) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (radius_pos a).le (hM a)
  have hU : 0 ≤ ∑ a : Index j,
      if responseCalibrationRingIndex a ∈ responseCalibrationThirdRings j then Real.sqrt (radius a) * X a else 0 := by
    apply Finset.sum_nonneg
    intro a _
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) (hX a)
    · exact le_rfl
  exact mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hA) hC)) (sq_nonneg _)) hU

/-- One summand of the original count budget after physical transport,
including the finite count box of the divided gate. -/
def responseCalibrationTableLabWeight (c : Constants) (W : Windows) (start cap : ℝ)
    (K : ℝ) (d : ℕ) {m : ℕ} (k : Shell m) : ℝ :=
  let r := (2 : ℝ)^d
  let j := W.stage r
  let n := (responseCalibrationJointCounts j).value m (r • k)
  r * (if n ∈ responseCalibrationGateCountBox c j r then
    K * responseCalibrationTableMain r n + responseCalibrationTableTolerance j else 0) *
      (gateValue c W start cap d k)^2

theorem responseCalibration_tableLabWeight_nonneg (c : Constants) (W : Windows)
    (start cap : ℝ) {K : ℝ} (hK : 0 ≤ K) (d : ℕ) {m : ℕ} (k : Shell m) :
    0 ≤ responseCalibrationTableLabWeight c W start cap K d k := by
  unfold responseCalibrationTableLabWeight
  dsimp only
  split
  · exact mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hK (responseCalibration_tableMain_nonneg (by positivity) _))
        (responseCalibration_tableTolerance_pos _).le)) (sq_nonneg _)
  · simp

theorem responseCalibration_tableLabWeight_le (c : Constants) (W : Windows) (start cap : ℝ)
    (K : ℝ) (d : ℕ) (hl : Late c W d) {m : ℕ} (k : Shell m) :
    responseCalibrationTableLabWeight c W start cap K d k ≤
      max 1 K * responseCalibrationInstalledAnnularPrice c W start cap
        responseCalibrationAnchorRings (responseCalibrationThirdRings (W.stage ((2 : ℝ)^d))) d k := by
  let r := (2 : ℝ)^d
  let j := W.stage r
  let n := (responseCalibrationJointCounts j).value m (r • k)
  let w := gateValue c W start cap d k
  let B := responseCalibrationTableMain r n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hj : 3 ≤ j := hl.stage
  have hB : 0 ≤ B := responseCalibration_tableMain_nonneg hr n
  have hErr : w^2 * responseCalibrationTableTolerance j ≤ Real.exp (-(j : ℝ)) := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg w) (gateValue_bound c W start cap d k) 2
    rw [sq_abs] at h₁
    have h₂ : w^2 ≤ max 1 (((j : ℝ)^128)^2) := h₁.trans (le_max_right _ _)
    have hDen : 0 < max 1 (((j : ℝ)^128)^2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_right h₂ (responseCalibration_tableTolerance_pos j).le).trans_eq ?_
    dsimp [responseCalibrationTableTolerance]
    field_simp
  have hMain := responseCalibration_tableMain_eq_laboratory hj d m k
  have hBudget : responseCalibrationInstalledAnnularPrice c W start cap responseCalibrationAnchorRings
      (responseCalibrationThirdRings j) d k = if w ≠ 0 then
        r * (w^2 * B + Real.exp (-(j : ℝ))) else 0 := by
    unfold responseCalibrationInstalledAnnularPrice
    dsimp only
    rw [show BH.r d = r from rfl, show gateValue c W start cap d k = w from rfl]
    change _ = if w ≠ 0 then r * (w^2 * responseCalibrationTableMain r n + _) else 0
    rw [show responseCalibrationTableMain r n = _ from hMain]
    split
    · ring
    · rfl
  rw [hBudget]
  by_cases hw : w = 0
  · have hw' : gateValue c W start cap d k = 0 := hw
    simp [responseCalibrationTableLabWeight, hw', hw]
  · rw [ite_eq_left hw]
    unfold responseCalibrationTableLabWeight
    change r * (if n ∈ responseCalibrationGateCountBox c j r then
      K * B + responseCalibrationTableTolerance j else 0) * w^2 ≤ _
    split
    · have hM := mul_le_mul_of_nonneg_right (le_max_right 1 K) (mul_nonneg (sq_nonneg w) hB)
      have hE := le_mul_of_one_le_left (Real.exp_pos (-(j : ℝ))).le (le_max_left 1 K)
      calc
        _ = r * (K * (w^2 * B) + w^2 * responseCalibrationTableTolerance j) := by ring
        _ ≤ r * (max 1 K * (w^2 * B) + max 1 K * Real.exp (-(j : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hM (hErr.trans hE)) hr
        _ = _ := by ring
    · rw [mul_zero, zero_mul]
      exact mul_nonneg (zero_le_one.trans (le_max_left 1 K))
        (mul_nonneg hr (add_nonneg (mul_nonneg (sq_nonneg w) hB) (Real.exp_pos _).le))

private def spinMassDensity {c : Constants} (x : Realized c) (v : x.H.E) (m : ℕ)
    (k : Shell m) : ℝ := ∑ a : Spins m, ‖x.F.wave m v k a‖^2

private theorem spinMassDensity_nonneg {c : Constants} (x : Realized c) (v : x.H.E) (m : ℕ)
    (k : Shell m) : 0 ≤ spinMassDensity x v m k := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem spinMassDensity_measurable {c : Constants} (x : Realized c) (v : x.H.E) (m : ℕ) :
    AEMeasurable (spinMassDensity x v m) volume := by
  have h := Finset.aemeasurable_sum (Finset.univ : Finset (Spins m)) fun i _ =>
    ((x.F.valid m v).1 i).aemeasurable.norm.pow_const 2
  convert h using 1
  funext k
  rw [Finset.sum_apply]
  rfl

private def sectorAnnularBudget {c : Constants} (x : Realized c) (W : Windows) (start cap : ℝ)
    (d : ℕ) (v : x.H.E) (m : ℕ) : ℝ :=
  ∫ k : Shell m, responseCalibrationInstalledAnnularPrice c W start cap
    responseCalibrationAnchorRings (responseCalibrationThirdRings (W.stage ((2 : ℝ)^d))) d k *
      spinMassDensity x v m k

private theorem tableLabWeight_hasSum {c : Constants} (x : Realized c) (W : Windows)
    (start cap K : ℝ) (d : ℕ) (v : x.H.E) :
    let r := (2 : ℝ)^d
    let j := W.stage r
    let Q := responseCalibrationGateCountBox c j r
    let u (n : Index j → ℕ) := responseCalibrationCountPiece (fockCoordinates x.F) n
      (gated x W start cap d v)
    HasSum (fun m => ∫ k : Shell m,
      responseCalibrationTableLabWeight c W start cap K d k * spinMassDensity x v m k)
      (r * ∑ n ∈ Q, (K * responseCalibrationTableMain r n + responseCalibrationTableTolerance j) *
        ‖u n‖^2) := by
  intro r j Q u
  refine ((responseCalibration_gated_countPrice_hasSum x W start cap d Q
    (fun n => K * responseCalibrationTableMain r n + responseCalibrationTableTolerance j) v).mul_left r).congr_fun
    fun m => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  unfold responseCalibrationTableLabWeight spinMassDensity
  dsimp only
  ring

/-- The full installed table commutator with the original laboratory
annular budget, evaluated on the unscaled incident and test vectors. -/
theorem einsteinTable_gated_commutator_laboratory_le (c : Constants) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (j : ℕ) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
      , ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (d : ℕ), r₀ ≤ (2 : ℝ)^d →
        ∀ (x : Realized c) (W : Windows) (start cap D : ℝ), 0 ≤ cap → 0 ≤ D →
        ∀ (_hl : Late c W d) (_hj : W.stage ((2 : ℝ)^d) = j) (v w : x.H.E),
        (∀ y ∈ ({v,w} : Finset x.H.E), ∀ m, Integrable (fun k : Shell m =>
          (freeTotal c.hbar k).1 * spinMassDensity x y m k) volume) →
        (∀ y ∈ ({v,w} : Finset x.H.E), Summable (fun m => ∫ k : Shell m,
          (freeTotal c.hbar k).1 * spinMassDensity x y m k)) →
        let r := (2 : ℝ)^d
        let P := x.F.energy.P (Icc 0 D)
        let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
        let T := atScale x W start cap d (einsteinTable c L hL (W.stage r))
        ‖entryCommutatorValue P E T v w‖ ≤ K *
          ((∑' m, sectorAnnularBudget x W start cap d v m) +
            ∑' m, sectorAnnularBudget x W start cap d w m) := by
  obtain ⟨K, hK, hUse⟩ := einsteinTable_gated_commutator_le c
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro j L hL
  have hBasis (a : ℝ) := exists_hilbertBasis ℂ (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
  choose _I basis _hBasis using hBasis
  obtain ⟨r₀, hr₀, hTable⟩ := hUse j L hL (responseCalibrationTableTolerance j)
    (responseCalibration_tableTolerance_pos j) basis
  refine ⟨r₀, hr₀, ?_⟩
  intro d hd x W start cap D hCap hD hl hj v w hInt hSum
  subst j
  intro r P E T
  let j := W.stage r
  let R := responseCalibrationAnchorRings
  let U := responseCalibrationThirdRings j
  have hR : R ⊆ responseCalibrationRetainedRings j := responseCalibration_anchorRings_subset hl.stage
  have hU : U ⊆ responseCalibrationRetainedRings j := Finset.filter_subset _ _
  have hUCap (i : ℤ) (hi : i ∈ U) : (2 : ℝ)^i ≤ 2 := by
    have h := (Finset.mem_filter.mp hi).2.le
    simpa only [zpow_one] using (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr h
  obtain ⟨C, hC, hBudget⟩ := responseCalibration_installedAnnularPrice_sum c W start cap hCap
    R (K := 2) (by norm_num)
  let B (m : ℕ) (k : Shell m) :=
    responseCalibrationInstalledAnnularPrice c W start cap R U d k
  have hPay (m : ℕ) (k : Shell m) : B m k ≤ C * (freeTotal c.hbar k).1 := by
    have h := hBudget {d} (fun _ => U) m k
      (fun s hs => by simpa only [Finset.mem_singleton.mp hs] using hl)
      (fun s hs _ => by obtain rfl := Finset.mem_singleton.mp hs; exact hR)
      (fun s hs _ => by obtain rfl := Finset.mem_singleton.mp hs; exact hU)
      (fun _ _ i hi => hUCap i hi)
    simpa only [Finset.sum_singleton, B] using h
  have hB₀ (m : ℕ) (k : Shell m) : 0 ≤ B m k :=
    responseCalibration_installedAnnularPrice_nonnegative c W start cap R U d k
  have hI (y : x.H.E) (hy : y ∈ ({v,w} : Finset x.H.E)) (m : ℕ) :
      Integrable (fun k => B m k * spinMassDensity x y m k) volume :=
    ((hInt y hy m).const_mul C).mono'
      (((responseCalibration_installedAnnularPrice_measurable c W start cap R U d m).aemeasurable).mul
        (spinMassDensity_measurable x y m)).aestronglyMeasurable
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (mul_nonneg (hB₀ m k) (spinMassDensity_nonneg x y m k)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hPay m k) (spinMassDensity_nonneg x y m k))
  have hS (y : x.H.E) (hy : y ∈ ({v,w} : Finset x.H.E)) :
      Summable (sectorAnnularBudget x W start cap d y) := by
    apply Summable.of_nonneg_of_le (fun m => integral_nonneg fun k =>
      mul_nonneg (hB₀ m k) (spinMassDensity_nonneg x y m k)) ?_ ((hSum y hy).mul_left C)
    intro m
    rw [← integral_const_mul]
    exact integral_mono (hI y hy m) ((hInt y hy m).const_mul C) (fun k => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hPay m k) (spinMassDensity_nonneg x y m k))
  have hDiag (y : x.H.E) (hy : y ∈ ({v,w} : Finset x.H.E)) :
      r * ∑ n ∈ responseCalibrationGateCountBox c j r,
        (K * responseCalibrationTableMain r n + responseCalibrationTableTolerance j) *
          ‖responseCalibrationCountPiece (fockCoordinates x.F) n (gated x W start cap d y)‖^2 ≤
      max 1 K * ∑' m, sectorAnnularBudget x W start cap d y m := by
    have hDg := tableLabWeight_hasSum x W start cap K d y
    rw [← hDg.tsum_eq, ← tsum_mul_left]
    refine hDg.summable.tsum_le_tsum (fun m => ?_) ((hS y hy).mul_left _)
    unfold sectorAnnularBudget
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun k => mul_nonneg (responseCalibration_tableLabWeight_nonneg c W start cap hK d k)
        (spinMassDensity_nonneg x y m k)
    · exact (hI y hy m).const_mul _
    · exact ae_of_all _ fun k => by
        dsimp only
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (responseCalibration_tableLabWeight_le c W start cap K d hl k)
          (spinMassDensity_nonneg x y m k)
  refine (hTable d hd x W start cap D hD hl rfl v w).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (hDiag v (by simp)) (hDiag w (by simp))

end QG.Scalar.Scattering.ParticleCalibration
