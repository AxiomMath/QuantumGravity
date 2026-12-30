import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledGatedCounts

/-! Sum the two ordered spectator families on the same gated vectors. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry Canonical.RadialDelay
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private originalRowMain_nonneg from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledShiftSum

private def gatedSliceDifference {c : Constants} (x : Realized c)
    (W : Windows) (start cap D : ℝ) (d : ℕ) {j : ℕ}
    (T : BandKernel c j) (z : ℕ × ℕ) (v w : x.H.E) : ℂ :=
  let r := (2 : ℝ)^d
  let G := gated x W start cap d
  let P := x.F.energy.P (Icc 0 D)
  let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
  ((r^2 : ℝ) : ℂ) *
    (⟪G (P (E w)), T.slice x d z (G (P v))⟫_ℂ -
      ⟪G (P w), T.slice x d z (G (P (E v)))⟫_ℂ)

private theorem entry_hasSum_sliceDifference {c : Constants} (x : Realized c)
    (W : Windows) (start cap D : ℝ) (d : ℕ)
    (T : BandKernel c (W.stage ((2 : ℝ)^d))) (hl : Late c W d) (v w : x.H.E) :
    let P := x.F.energy.P (Icc 0 D)
    let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
    let f := gatedSliceDifference x W start cap D d T
    HasSum (fun z => f z v w - conj (f z w v))
      (⟪P (E w), T.entry x W start cap d (P v)⟫_ℂ -
        ⟪P w, T.entry x W start cap d (P (E v))⟫_ℂ) := by
  intro P E f
  refine ((T.entry_hasSum x W start cap d hl (P v) (P (E w))).sub
    (T.entry_hasSum x W start cap d hl (P (E v)) (P w))).congr_fun fun z => ?_
  dsimp only [f, gatedSliceDifference]
  rw [map_mul, map_sub, Complex.conj_ofReal]
  ring

private theorem spectatorPrice_le {c : Constants} {x : Realized c} {j : ℕ}
    (A : Finset (Index j → ℕ)) (price : (Index j → ℕ) → ℝ)
    (hPrice : ∀ n ∈ A, 0 ≤ price n) (a : ℕ) (u : (Index j → ℕ) → x.H.E) :
    let C (z : ℕ × ℕ) := trialAnnularProjection x.F (unitBand_measurable j) (z.1+a) z.2
    let f (z : ℕ × ℕ) := ∑ n ∈ A, price n * ‖C z (u n)‖^2
    Summable f ∧ ∑' z, f z ≤ ∑ n ∈ A, price n * ‖u n‖^2 := by
  intro C f
  have h (n : Index j → ℕ) : Summable fun z => price n * ‖C z (u n)‖^2 :=
    (trialAnnularProjection_sq_summable x.F (unitBand_measurable j) a (u n)).mul_left _
  refine ⟨summable_sum (s := A) fun n _ => h n, ?_⟩
  calc
    ∑' z, f z = ∑ n ∈ A, ∑' z, price n * ‖C z (u n)‖^2 :=
      Summable.tsum_finsetSum fun n _ => h n
    _ ≤ _ := Finset.sum_le_sum fun n hn => by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (trialAnnularProjection_sq_tsum_le x.F (unitBand_measurable j) a (u n)) (hPrice n hn)

/-- The paired entry costs at most twice the sum of the two original
endpoint prices. The spectator sum has no count-dependent factor. -/
theorem bandKernel_entry_commutator_le_of_slice {c : Constants} (x : Realized c)
    (W : Windows) (start cap D : ℝ) (d : ℕ)
    (T : BandKernel c (W.stage ((2 : ℝ)^d))) (hl : Late c W d)
    (A : Finset (Index (W.stage ((2 : ℝ)^d)) → ℕ))
    (price : (Index (W.stage ((2 : ℝ)^d)) → ℕ) → ℝ)
    (hPrice : ∀ n ∈ A, 0 ≤ price n)
    (hSlice : ∀ (z : ℕ × ℕ) (v w : x.H.E),
      let r := (2 : ℝ)^d
      let C (p : ℕ) := trialAnnularProjection x.F (unitBand_measurable (W.stage r)) (z.1+(p+2)) z.2
      let u (v : x.H.E) (n : Index (W.stage r) → ℕ) :=
        responseCalibrationCountPiece (fockCoordinates x.F) n (gated x W start cap d v)
      ‖gatedSliceDifference x W start cap D d T z v w‖ ≤
        r * ∑ n ∈ A, price n * (‖C T.i (u v n)‖^2 + ‖C T.o (u w n)‖^2))
    (v w : x.H.E) :
    let r := (2 : ℝ)^d
    let P := x.F.energy.P (Icc 0 D)
    let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
    let u (v : x.H.E) (n : Index (W.stage r) → ℕ) :=
      responseCalibrationCountPiece (fockCoordinates x.F) n (gated x W start cap d v)
    ‖⟪P (E w), T.entry x W start cap d (P v)⟫_ℂ -
        ⟪P w, T.entry x W start cap d (P (E v))⟫_ℂ‖ ≤
      2 * r * ∑ n ∈ A, price n * (‖u v n‖^2 + ‖u w n‖^2) := by
  intro r P E u
  let C (p : ℕ) (z : ℕ × ℕ) :=
    trialAnnularProjection x.F (unitBand_measurable (W.stage r)) (z.1+(p+2)) z.2
  let F (p : ℕ) (v : x.H.E) (z : ℕ × ℕ) := ∑ n ∈ A, price n * ‖C p z (u v n)‖^2
  let Z (v : x.H.E) := ∑ n ∈ A, price n * ‖u v n‖^2
  have hF (p : ℕ) (y : x.H.E) :
      Summable (F p y) ∧ (∑' z, F p y z) ≤ Z y := spectatorPrice_le A price hPrice (p+2) (u y)
  let b (z : ℕ × ℕ) := r * ((F T.i v z + F T.o w z) + (F T.i w z + F T.o v z))
  have hb := (((hF T.i v).1.hasSum.add (hF T.o w).1.hasSum).add
    ((hF T.i w).1.hasSum.add (hF T.o v).1.hasSum)).mul_left r
  have hs := entry_hasSum_sliceDifference x W start cap D d T hl v w
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hBound (z : ℕ × ℕ) (v w : x.H.E) :
      ‖gatedSliceDifference x W start cap D d T z v w‖ ≤ r * (F T.i v z + F T.o w z) := by
    simpa only [F, mul_add, Finset.sum_add_distrib] using hSlice z v w
  refine (hs.norm_le_of_bounded (g := b) hb (fun z => ?_)).trans ?_
  · change ‖gatedSliceDifference x W start cap D d T z v w -
      conj (gatedSliceDifference x W start cap D d T z w v)‖ ≤ b z
    refine (norm_sub_le _ _).trans ?_
    dsimp only [b]
    rw [Complex.norm_conj, mul_add]
    exact add_le_add (hBound z v w) (hBound z w v)
  · calc
      _ ≤ r * ((Z v + Z w) + (Z w + Z v)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (hF T.i v).2 (hF T.o w).2)
            (add_le_add (hF T.i w).2 (hF T.o v).2)) hr
      _ = _ := by
        simp only [Z, mul_add, Finset.sum_add_distrib]
        ring

/-- The literal paired Einstein entry with two fixed-window cubic slots.
The stage threshold is independent of both spectator counts, the physical
realization, the gate parameters, and the incident and test vectors. -/
theorem einsteinKernel_gatedEntry_originalAnnular_le
    (c : Constants) {L₀ H₀ : ℝ} (hL₀ : 0 < L₀) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {j : ℕ} (B : Assignment j) (L : ℝ) (σ : Equiv.Perm (Fin 3))
      (hL : 0 < L) (e : {e // e ∈ terms c B}),
      L₀ ≤ radius (B.2.2 (σ 0)) → 2 * radius (B.2.2 (σ 0)) ≤ H₀ →
      L₀ ≤ radius (B.2.2 (σ 1)) → 2 * radius (B.2.2 (σ 1)) ≤ H₀ → radius (B.2.2 (σ 2)) ≤ H₀ →
      ∀ (η : ℝ), 0 < η →
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (d : ℕ), r₀ ≤ (2 : ℝ)^d →
        ∀ (x : Realized c) (W : Windows) (start cap D : ℝ), 0 ≤ D →
        ∀ (_hl : Late c W d) (hj : W.stage ((2 : ℝ)^d) = j) (v w : x.H.E),
        let r := (2 : ℝ)^d
        let T : BandKernel c (W.stage r) := hj.symm ▸ einsteinKernel c B hL e
        let P := x.F.energy.P (Icc 0 D)
        let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
        let u (v : x.H.E) (n : Index j → ℕ) :=
          responseCalibrationCountPiece (fockCoordinates x.F) n (gated x W start cap d v)
        ‖⟪P (E w), T.entry x W start cap d (P v)⟫_ℂ -
            ⟪P w, T.entry x W start cap d (P (E v))⟫_ℂ‖ ≤
          2 * r * ∑ n ∈ responseCalibrationGateCountBox c j r,
            (responseCalibrationSelectedWeight c B e *
              (K * (1 + radius B.1 + radius B.2.1) * responseCalibrationOriginalRowMain B (σ 2) r n + η)) *
              (‖u v n‖^2 + ‖u w n‖^2) := by
  obtain ⟨K, hK, hUse⟩ := einsteinKernel_gatedSlice_originalAnnular_le c hL₀ hH₀
  refine ⟨K, hK, ?_⟩
  intro j B L σ hL e h₀ h₀H h₁ h₁H h₂H η hη I basis
  let M := allowance c j + 6
  have hM : 1 ≤ M := by dsimp [M]; linarith [allowance_nonneg c j]
  obtain ⟨r₀, hr₀, hSlice⟩ := hUse B L σ hL e h₀ h₀H h₁ h₁H h₂H η M hη hM basis
  refine ⟨r₀, hr₀, ?_⟩
  intro d hR x W start cap D hD hl hj v w
  subst j
  intro r T P E u
  have hR₁ : 1 ≤ r := hr₀.trans hR
  let A := responseCalibrationGateCountBox c (W.stage r) r
  let p (n : Index (W.stage r) → ℕ) :=
    responseCalibrationSelectedWeight c B e *
      (K * (1 + radius B.1 + radius B.2.1) * responseCalibrationOriginalRowMain B (σ 2) r n + η)
  have hp (n : Index (W.stage r) → ℕ) (_ : n ∈ A) : 0 ≤ p n := by
    have hS : 0 ≤ 1 + radius B.1 + radius B.2.1 := by
      linarith [radius_pos B.1, radius_pos B.2.1]
    exact mul_nonneg (responseCalibration_selectedWeight_nonneg c B e)
      (add_nonneg (mul_nonneg (mul_nonneg hK hS)
        (originalRowMain_nonneg B (zero_le_one.trans hR₁) (σ 2) n)) hη.le)
  refine bandKernel_entry_commutator_le_of_slice x W start cap D d T hl A p hp ?_ v w
  intro z v' w' r' C u'
  let G := gated x W start cap d
  let S := fockCoordinates x.F
  let f (n : Index (W.stage r) → ℕ) := C T.i (u' v' n)
  let g (n : Index (W.stage r) → ℕ) := C T.o (u' w' n)
  have hf : (∑ n ∈ A, f n) = C T.i (G v') := by
    dsimp only [f]
    rw [← map_sum, responseCalibration_gated_countPiece_sum x W start cap d hl v']
  have hg : (∑ n ∈ A, g n) = C T.o (G w') := by
    dsimp only [g]
    rw [← map_sum, responseCalibration_gated_countPiece_sum x W start cap d hl w']
  have hSharp (k : ℕ) (y : x.H.E) (n : Index (W.stage r) → ℕ) :
      responseCalibrationSharp S n (C k (u' y n)) := by
    rw [responseCalibration_annularProjection_countPiece x (z.1+(k+2)) z.2 n (G y)]
    exact responseCalibration_countPiece_sharp S n _
  have hCap (n : Index (W.stage r) → ℕ) (hn : n ∈ A) (a) :
      ((n a + 5 : ℕ) : ℝ) ≤ (M*r)^2 := responseCalibration_gateCountBox_cap c hR₁ hn a
  have h := hSlice d hR x W start cap D hD z.1 z.2 v' w' A f g hf hg
    (fun n _ => hSharp T.i v' n) (fun n _ => hSharp T.o w' n) hCap
  refine h.trans_eq ?_
  dsimp only [p]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm]

end QG.Scalar.Scattering.ParticleCalibration
