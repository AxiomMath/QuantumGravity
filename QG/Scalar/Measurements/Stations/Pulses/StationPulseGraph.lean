import QG.Scalar.Measurements.Stations.Pulses.StationPulseCompare
import QG.Scalar.Measurements.Stations.Pulses.StationPulseLowerFit
import QG.Scalar.Measurements.Stations.Pulses.StationPulseFitPair

/-! Spectral Taylor bounds at the three required orders of the moving flip. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {σ r : ℝ} {h : ℝ → ℝ}
variable {G : Spectrum H} {U : ℝ → Unitary H H} {s : ℝ}

private theorem first (hU : Stone G U) (F : Unitary H H) (B : Op H)
    {x a b a' b' c d e : H.E} (hσ : 0 ≤ σ)
    (ha : Graph G.operator x a') (hb : Graph G.operator (F x) b')
    (hc : Graph G.operator a' c) (hd : Graph G.operator (F a') d)
    (he : Graph G.operator b' e)
    (ht : σ*‖B x - U (-s) (F (U s x))‖ ≤ r)
    (h₁ : σ*|s| * (‖a'-a‖ + ‖b'-b‖) ≤ r)
    (h₂ : σ*|s|^2*(‖c‖ + ‖d‖ + ‖e‖) ≤ r) :
    let E := (-Complex.I) • (B - unitaryOp F)
    σ*‖E x - (s:ℂ) • (F a - b)‖ ≤ 4*r := by
  have hr := (mul_nonneg hσ (norm_nonneg _)).trans ht
  have h₂' : σ*|s|^2*(‖c‖/2 + ‖d‖ + ‖e‖/2) ≤ r :=
    (mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg c,norm_nonneg e])
      (mul_nonneg hσ (sq_nonneg _))).trans h₂
  apply (mul_le_mul_of_nonneg_left
    (stationPulseConjugateFitOne hU F B s a b ha hb hc hd he) hσ).trans
  linarith only [ht,h₁,h₂',hr]

private theorem zeroPair (hU : Stone G U) (F : Unitary H H) (hF : ∀ w, F (F w) = w)
    (B : Op H) {y a b : H.E}
    (ha : Graph G.operator y a) (hb : Graph G.operator (F y) b)
    (ht : σ^2*‖B y - U (-s) (F (U s y))‖ ≤ r)
    (ht' : σ^2*‖B (F y) - U (-s) (F (U s (F y)))‖ ≤ r)
    (hg : σ^2*|s| * (‖a‖ + ‖b‖) ≤ r) :
    let E := (-Complex.I) • (B - unitaryOp F)
    σ^2*‖E y‖ ≤ 4*r ∧ σ^2*‖E (F y)‖ ≤ 4*r := by
  have hr := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans ht
  have hc : Graph G.operator (F (F y)) a := by rwa [hF]
  constructor
  · apply (mul_le_mul_of_nonneg_left
      (stationPulseConjugateFitZero hU F B s ha hb) (sq_nonneg σ)).trans
    linarith only [ht,hg,hr]
  · apply (mul_le_mul_of_nonneg_left
      (stationPulseConjugateFitZero hU F B s hb hc) (sq_nonneg σ)).trans
    linarith only [ht',hg,hr]

/-- Here A gives the actual logarithmic generator on the specified
columns. The fitted first and second actions are a,b and c,d,e,f.
The derivative acts by p,q. The moving operator B can be cut on both
sides, with the displayed discrepancies estimated by the count tails. -/
theorem stationPulseGraph (hU : Stone G U) (F : Unitary H H) (hF : ∀ w, F (F w) = w)
    (B : Op H) (v a b c d e f p q : H.E) (A : H.E → H.E) (hσ : 0 ≤ σ) (s : ℝ) :
    let x := stationPulseX F a b
    let y := stationPulseY F p q d f
    let z := stationPulseZ F c d e f
    let a' := A v
    let b' := A (F v)
    let c' := A a'
    let d' := A (F a')
    let e' := A b'
    let f' := A (F b')
    let cut := fun w => ‖B w - U (-s) (F (U s w))‖
    (∀ w ∈ ({v,F v,a',F a',b',F b',c',F c',d',e',F e',f',x,F x,
      A x,F (A x),A (F x),F (A (F x)),y,F y,z,F z} : Set H.E), Graph G.operator w (A w)) →
    (∀ w ∈ ({v,F v} : Set H.E), cut w ≤ r) →
    (∀ w ∈ ({x,F x} : Set H.E), σ*cut w ≤ r) →
    (∀ w ∈ ({y,F y,z,F z} : Set H.E), σ^2*cut w ≤ r) →
    |s| * (‖a' - (a + (s:ℂ) • p)‖ + ‖b' - (b + (s:ℂ) • q)‖) ≤ r →
    |s|^2*(‖c'-c‖ + ‖d'-d‖ + ‖e'-e‖ + ‖f'-f‖) ≤ r →
    |s|^3*(‖A c'‖ + ‖A (F c')‖ + ‖A d'‖ + ‖A e'‖ + ‖A (F e')‖ + ‖A f'‖) ≤ r →
    σ*|s| * (‖A x - (2:ℂ)⁻¹ • (c-f)‖ + ‖A (F x) - (2:ℂ)⁻¹ • (d-e)‖) ≤ r →
    σ*|s|^2*(‖A (A x)‖ + ‖A (F (A x))‖ + ‖A (A (F x))‖) ≤ r →
    σ*|s|^2*(‖A (A (F x))‖ + ‖A (F (A (F x)))‖ + ‖A (A x)‖) ≤ r →
    σ^2*|s| * (‖A y‖ + ‖A (F y)‖) ≤ r → σ^2*|s| * (‖A z‖ + ‖A (F z)‖) ≤ r →
    StationPulseVariation F B v x y z σ s (4*r) := by
  intro x y z a' b' c' d' e' f' cut hg h₀ h₁ h₂ ha hb hc hx hd he hy hz
  have h := stationPulseFitPair hU F hF B s a b c d e f p q
    (hg v (by simp)) (hg (F v) (by simp)) (hg a' (by simp)) (hg (F a') (by simp))
    (hg b' (by simp)) (hg (F b') (by simp)) (hg c' (by simp)) (hg (F c') (by simp))
    (hg d' (by simp)) (hg e' (by simp)) (hg (F e') (by simp)) (hg f' (by simp))
    (h₀ v (by simp)) (h₀ (F v) (by simp)) ha hb hc
  have hu := first hU F B hσ (hg x (by simp)) (hg (F x) (by simp))
    (hg (A x) (by simp)) (hg (F (A x)) (by simp)) (hg (A (F x)) (by simp))
    (h₁ x (by simp)) hx hd
  have hx' : Graph G.operator (F (F x)) (A x) := by rw [hF]; exact hg x (by simp)
  rw [add_comm ‖A x - _‖] at hx
  have hv := first hU F B hσ (hg (F x) (by simp)) hx'
    (hg (A (F x)) (by simp)) (hg (F (A (F x))) (by simp)) (hg (A x) (by simp))
    (h₁ (F x) (by simp)) hx he
  obtain ⟨_,_,hX,hX'⟩ := stationPulseOdd F hF a b c d e f p q s
  dsimp only at hu hv hX hX'
  rw [hX, smul_smul, mul_comm (s:ℂ)] at hu
  rw [hX', smul_smul, mul_neg, mul_comm (s:ℂ)] at hv
  have hY := zeroPair hU F hF B (hg y (by simp)) (hg (F y) (by simp))
    (h₂ y (by simp)) (h₂ (F y) (by simp)) hy
  have hZ := zeroPair hU F hF B (hg z (by simp)) (hg (F z) (by simp))
    (h₂ z (by simp)) (h₂ (F z) (by simp)) hz
  exact ⟨h.1,h.2,hu,hv,hY.1,hY.2,hZ⟩

end QG.Scalar.Measurements.Stations
