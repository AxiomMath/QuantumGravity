import QG.Scalar.Fields.Returns.Gap.RareReturnReachedCentredKick
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonIncidentColumns

/-! The vacuum-centred opening column in the exact outgoing displacement frame. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {H : Hilbert} {c : Constants}

set_option maxHeartbeats 1000000 in
/-- Removing the literal opening displacement leaves a joint-graph
error of order `|b| + L*b²`, with the exact scalar of the physical kick.
The ordinary comoving displacement stays in a fixed annulus and bounded
norm throughout the unit scaled-strength window. -/
theorem rareReturn_incident_opening_centred_joint (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) {g : Amp}, Amplitude g →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
        ‖shift g‖ ≤ L*N → ∀ {b : ℝ}, |L*b| ≤ 1 → ∀ {z : Amp}, Amplitude z →
        (∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → z k = 0) →
        normAmp z ≤ N → dilate L z = (b : ℂ) • g →
        let a := wave (-1/c.hbar) (b^3 * (A.form (shift g)).r)
        let v := (S.scaling L).symm
          (S.displacement (-((b : ℂ) • g)) (A.W S B ((b : ℂ) • g) S.vac))
        (S.jointEnergy c.hbar 1).graphBound m (v-a • S.vac) (G L*(|b|+L*b^2)) := by
  obtain ⟨D,hD,hDispl⟩ := rareReturn_reached_annular_displacement_joint_power S c.quantum m
  obtain ⟨D',hD',hDispl'⟩ := rareReturn_reached_annular_displacement_joint_power S c.quantum (m+1)
  obtain ⟨G,hG,hKick⟩ := rareReturn_closing_lastKick_joint_move A S hδ hM hN m
  let P (j : ℕ) (C r : ℝ) :=
    (3+C*((c.hbar*M+1)*((1+M)^j*(1+δ^(-3/4 : ℝ)))*r)+(c.hbar*M+1)*r^2)^j
  have hP (j : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ P j C N := by
    unfold P
    positivity [c.quantum.le]
  have hPM (j : ℕ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hrN : r ≤ N) :
      P j C r ≤ P j C N := by
    unfold P
    gcongr <;> positivity [c.quantum.le]
  have hGabs : subpower atTop id (fun L => |G L|) 0 := by
    intro p hp
    simpa only [abs_abs] using hG p hp
  refine ⟨fun L => (P m D N*P (m+1) D' N)*|G L|,
    radialSubpower_mul (radialSubpower_const _) hGabs,
    fun L => by positivity [hP m hD.le,hP (m+1) hD'.le], ?_⟩
  filter_upwards [hKick,eventually_ge_atTop (1 : ℝ)] with L hKick hL
  intro B g hg hBand hNorm b hb z hz hzBand hzN hDil a v
  have hp : 0 < L := zero_lt_one.trans_le hL
  let V := S.scaling L
  let J := S.jointEnergy c.hbar 1
  let p : Amp := (b : ℂ) • g
  have hSc : V (S.displacement z S.vac) = S.displacement p S.vac := by
    rw [S.scaling_displacement hp hz, hDil, S.scaling_vac hp]
  have hNormZ : 0 ≤ normAmp z := by unfold normAmp; positivity
  obtain ⟨y,hy,hyN⟩ := hDispl' hδ hM hz hzBand
    (by simpa only [Nat.cast_succ] using relativeEntry_vacuum_joint_graph S c.hbar ((m : ℝ)+1))
  have hyP : ‖y‖ ≤ P (m+1) D' N := by
    rw [S.vac_norm,mul_one] at hyN
    exact hyN.trans (hPM _ hD'.le hNormZ hzN)
  have hb' : |L*(-b)| ≤ 1 := by simpa only [mul_neg,abs_neg] using hb
  obtain ⟨u,hu,huN⟩ := hKick B hg hBand hNorm hb' hy
  have hWord : A.W S B (-(((-b : ℝ) : ℂ) • g))
      (S.displacement (((-b : ℝ) : ℂ) • g) (V (S.displacement z S.vac))) =
      A.W S B p S.vac := by
    rw [Complex.ofReal_neg,neg_smul,neg_neg,hSc]
    exact congrArg (A.W S B p) (by
      simpa only [neg_neg] using
        S.displacement_inv (amplitude_neg (amplitude_smul (b : ℂ) hg)) S.vac)
  let w := A.W S B p S.vac
  have ha' : wave (1/c.hbar) ((-b)^3 * (A.form (shift g)).r) = a := by
    unfold a wave
    congr 2
    push_cast
    ring
  rw [hWord, ha'] at hu
  change Graph (J.power m) (a⁻¹ • V.symm w - S.displacement z S.vac) u at hu
  have huP : ‖u‖ ≤ |G L| *(|b|+L*b^2)*P (m+1) D' N := by
    rw [abs_neg,neg_sq] at huN
    have hs : 0 ≤ |b|+L*b^2 := by positivity
    exact huN.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_abs_self _) hs) hyP (norm_nonneg _) (by positivity))
  have hNeg : ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → (-z) k = 0 :=
    hzBand.mono fun k hk h => by simp [hk h]
  obtain ⟨u',hu',hu'N⟩ := hDispl hδ hM (amplitude_neg hz) hNeg hu
  have hnz : normAmp (-z) = normAmp z := by
    rw [← ampLp_norm (amplitude_neg hz), ← ampLp_norm hz, ampLp_neg hz,norm_neg]
  have hSc' : S.displacement (-z) (V.symm w) = V.symm (S.displacement (-p) w) := by
    apply V.injective
    have hNegDil : dilate L (-z) = -dilate L z := by
      funext k j
      simp [dilate]
    rw [S.scaling_displacement hp (amplitude_neg hz), hNegDil, hDil, V.apply_symm_apply,
      V.apply_symm_apply]
  rw [map_sub,map_smul,hSc'] at hu'
  have hInv : S.displacement (-z) (S.displacement z S.vac) = S.vac := by
    simpa only [neg_neg] using S.displacement_inv (amplitude_neg hz) S.vac
  rw [hInv] at hu'
  change Graph (J.power m) (a⁻¹ • v-S.vac) u' at hu'
  have ha : a ≠ 0 := by dsimp [a,wave]; exact Complex.exp_ne_zero _
  have hau : ‖a‖ = 1 := waveNorm _ _
  have hVec : a • (a⁻¹ • v-S.vac) = v-a • S.vac := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ ha,one_smul]
  refine ⟨a • u', ?_, ?_⟩
  · rw [← hVec]
    exact graphMem.mpr ((J.power m).graph.smul_mem _ (graphMem.mp hu'))
  · rw [norm_smul,hau,one_mul]
    rw [hnz] at hu'N
    calc
      ‖u'‖ ≤ P m D (normAmp z)*‖u‖ := hu'N
      _ ≤ P m D N*(|G L| *(|b|+L*b^2)*P (m+1) D' N) :=
        mul_le_mul (hPM _ hD.le hNormZ hzN) huP (norm_nonneg _) (hP m hD.le)
      _ = _ := by ring

end QG.Scalar.Fields
