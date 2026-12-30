import QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows

/-! Summation on the original projected Gaussian and an annular specialization. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Witness Boson Recognition QG.Spectral
open Canonical.BH.Calibration
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {guard : Guard.Cut x s J}

open private receiverMass_pos from QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows

/-- The physical input to the selected cut-Weyl word has the original
carrier installation and the literal number projection in their original order. -/
def selectedReceiverProjectedColumn (S : Sectors x.H) {p : Prior} {k : ℕ}
    {U : Tangent} (D : Difference p k U)
    (κ : Density (fockCarrier (S.fock c.hbar) (carrier D)))
    (I : Set ℝ) (L : ℝ) (i : ℕ) : x.H.E :=
  (S.fock c.hbar).number.P I ((installCarrierDensity (S.fock c.hbar) (carrier D) κ L).vec i)

/-- The normalized free energy of the full ordinary center. -/
def selectedReceiverCenterEnergy (E : Shear c) (L : ℝ) (g : Amp) : ℝ :=
  let f := selectedCutCenter E L g
  (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re

set_option maxHeartbeats 1000000 in
/-- The full projected Gaussian has summable off-aperture free price
and summable weighted corrected rows, under a finite centered-column
budget and a finite linear Stone budget. These premises do not require
a Fourier annulus. -/
theorem selectedReceiverGaussian_offScale (E : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {p : Prior} {k : ℕ} {U : Tangent} (D : Difference p k U)
    (κ : Density (fockCarrier (S.fock c.hbar) (carrier D))) (I : Set ℝ)
    {L e : ℝ} (hL : 1 ≤ L) (he : 0 < e)
    {g : Amp} (hg : Amplitude g) (v : Amp)
    (ha : e ≤ selectedReceiverCenterEnergy E L g)
    (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hf : Amplitude (selectedCutCenter E L g))
    (hf₁ : Amplitude (weightAmp (labelWeight 1) (selectedCutCenter E L g)))
    (hω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (selectedCutCenter E L g)))
    (hω₁ : Amplitude (weightAmp (fun k => c.hbar * ‖k‖)
      (weightAmp (labelWeight 1) (selectedCutCenter E L g))))
    {X : Spectrum x.H} (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (selectedCutCenter E L g)))))
    (T : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy))
    (hT : ∀ u, Graph X.operator u.1 (T u).1)
    (hStone : ∀ m < n+1, movingCoreBound T m (m+1) b)
    (hCore : ∀ i, selectedCutResidual E S B L g v (selectedReceiverProjectedColumn S D κ I L i) ∈
      movingEnergyCore (S.fock c.hbar).energy)
    {G : ℕ → ℝ} (hG : Summable (fun i => G i ^ 2))
    (hGraph : ∀ i, ‖movingCorePower (S.fock c.hbar).energy (n+1) ⟨_, hCore i⟩‖ ≤ G i)
    (h : Canonical.BH.Windows guard) {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ W) :
    let a := selectedReceiverCenterEnergy E L g
    let y (i : ℕ) := E.W S B g (x.F.D v (selectedReceiverProjectedColumn S D κ I L i))
    let F (i j : ℕ) := if s.floor ≤ j ∧ receiverOffScaleRow (L * a / c.mass) j
      then w j * Canonical.BH.corrected h j (y i) else 0
    let M := (L / c.mass) * (2 / (e/2) ^ (2*n+1)) * ((b+2)/L) ^ (2*(n+1))
    let K := W * (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h)^2)
    let P (i : ℕ) := receiverOffScalePrice x L a (y i)
    Summable P ∧ (∑' i, P i) ≤ M * (∑' i, G i ^ 2) ∧
      Summable (fun q : ℕ × ℕ => |F q.1 q.2|) ∧
      (∑' i, ∑' j, |F i j|) ≤ K * M * (∑' i, G i ^ 2) ∧
      ∀ i, Integrable ({t : ℝ | t/L ∉ Icc (a/2) (2*a)}.indicator (fun t => t/L))
        (x.F.energy.law (y i)) := by
  intro a y F M K P
  have hL₀ := zero_lt_one.trans_le hL
  have hMass := receiverMass_pos c
  let Q := {t : ℝ | t/L ∉ Icc (a/2) (2*a)}
  have hPos (i : ℕ) : 0 ≤ P i := by
    apply mul_nonneg _ (div_nonneg hL₀.le hMass.le)
    apply integral_nonneg_of_ae
    filter_upwards [positiveAE (QG.Boson.freeOrbit x.F c.quantum).positive (y i)] with t ht
    change 0 ≤ Q.indicator (fun t => t/L) t
    by_cases htQ : t ∈ Q
    · simpa only [indicator_of_mem htQ] using div_nonneg ht hL₀.le
    · rw [indicator_of_notMem htQ]
  have hPrice (i : ℕ) : Integrable (Q.indicator (fun t => t/L)) (x.F.energy.law (y i)) ∧
      P i ≤ M * G i ^ 2 := by
    have hMoment := selectedReceiver_centeredMoment E S B hF hL hg v (n+1) hb
      hf hf₁ hω hω₁ hX T hT hStone (hCore i)
    dsimp only at hMoment
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
      Nat.mul_comm (n+1) 2] at hMoment
    obtain ⟨hI, hB⟩ := receiverOffScale_energy
      (QG.Boson.freeOrbit x.F c.quantum).positive hL₀ he ha n hMoment.1
    refine ⟨hI, ?_⟩
    have hE : 0 ≤ 2 / (e/2) ^ (2*n+1) := by positivity
    have hFrac : 0 ≤ (b+2)/L := by positivity
    calc
      _ ≤ (2 / (e/2) ^ (2*n+1)) *
          (∫ t, |t/L-a| ^ (2*(n+1)) ∂x.F.energy.law (y i)) * (L / c.mass) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ (2 / (e/2) ^ (2*n+1)) * (((b+2)/L) ^ (n+1) * G i) ^ 2 * (L / c.mass) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMoment.2.trans ?_) hE)
          (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hFrac _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hGraph i) (pow_nonneg hFrac _)) 2
      _ = _ := by dsimp only [M]; rw [mul_pow, ← pow_mul, Nat.mul_comm (n+1) 2]; ring
  have hPS := Summable.of_nonneg_of_le hPos (fun i => (hPrice i).2) (hG.mul_left M)
  have hPSum := hPS.tsum_le_tsum (fun i => (hPrice i).2) (hG.mul_left M)
  rw [tsum_mul_left] at hPSum
  have hRows (i : ℕ) : Summable (fun j => |F i j|) ∧
      (∑' j, |F i j|) ≤ K * P i :=
    receiverOffScale_correctedRows h (y i) hL₀ hW w hw (hPrice i).1
  have hRS := Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun j => abs_nonneg (F i j)) (fun i => (hRows i).2)
    (hPS.mul_left K)
  have hKS : 0 ≤ K := by
    have hRatio : 0 ≤ correctionRatioSup h :=
      (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans
        (correctionRatio_le_sup h (j := s.floor) le_rfl)
    dsimp only [K]
    positivity
  refine ⟨hPS, hPSum, (summable_prod_of_nonneg (fun q : ℕ × ℕ => abs_nonneg (F q.1 q.2))).mpr
    ⟨fun i => (hRows i).1, hRS⟩, ?_, fun i => (hPrice i).1⟩
  have hRSum := hRS.tsum_le_tsum (fun i => (hRows i).2) (hPS.mul_left K)
  rw [tsum_mul_left] at hRSum
  exact hRSum.trans ((mul_le_mul_of_nonneg_left hPSum hKS).trans_eq (mul_assoc _ _ _).symm)

end QG.Scalar.Integration
