import QG.Scalar.Fields.Newton.Evolution.HighInactiveGraph
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTimeSteps
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertion

/-! Broad radial time insertion on the high angular miss. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private softEnergy_insertion_norm from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertion
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

/-- The rapid raw graph estimate absorbs the polynomial cost of the two
displaced energy insertions at every fixed comoving order. -/
theorem high_inactive_time {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := before c σ) F.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := before c σ) F.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial.symm univ n n)
    {L b : ℕ → ℝ} {x : ℕ → Amp} (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n); let d := L n * xNorm 0 y^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ)) :
    let y := fun n => toEnergy c (x n)
    BroadTimeSteps F completedSectors L b y y (fun n => normAmp (y n)^2) := by
  let E := (before c σ).F.energy
  have hE : E.nonnegative := (freeOrbit (before c σ).F c.quantum).positive
  have hF : (before c σ).F = completedSectors.fock c.hbar := rfl
  have hOrder : QG.Scalar.Integration.PowerOrderOn E F.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  obtain ⟨hy,hI⟩ := hx.labels hs.1 (tendsto_nhds_of_tendsto_nhdsWithin hs.2) S.design.windows
  obtain ⟨M,hM,hBound⟩ := hy.bounded
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  intro y φ hφ R D v hv m
  let p := 2*m
  let j := 4*(2*p+1)
  let l := L ∘ φ
  have hl : Tendsto l atTop atTop := hs.1.comp hφ
  obtain ⟨C,hC,hPower⟩ := softEnergy_insertion_power completedSectors hF hd₀ p
    hRadial hRadialInv (hOrders (p+1)).1 (hOrders p).2
  have hGraph := high_inactive_graph S trial R₀ hFlat hW hOrder hl (hy.comp hφ) (hI.comp hφ) hv (j+2)
  filter_upwards [hGraph, hφ.eventually hGap, hφ.eventually hb, (hy.comp hφ).smooth,
    hφ.eventually hBound, hl.eventually_ge_atTop 1, hl.eventually_ge_atTop (2*C),
    hl.eventually (softLabel_maximum M), hl.eventually (softLabel_radius c M hM (p+3) one_pos),
    hl.eventually (softLabel_radius c M hM (p+2) one_pos), hv.1, hv.2 (p+1)]
    with n hGraph hGap hb hValid hBound hl₁ hCAbs hMax hLabel₁ hLabel₂ hRange hTop
  intro _
  have hl₀ : 0 < l n := zero_lt_one.trans_le hl₁
  have hD := (norm_nonneg (v n)).trans hRange.2.2
  let g := l n • toAmp c (y (φ n))
  let U := (completedSectors.displacement g).trans (completedSectors.scaling (l n))
  let s := 1 + (l n)^2 * normAmp (y (φ n))^2
  obtain ⟨hg,hPair,hValid₁,hNorm₁⟩ := hLabel₁ hValid.1 hBound hValid.2
  obtain ⟨_,_,hValid₂,hNorm₂⟩ := hLabel₂ hValid.1 hBound hValid.2
  have hsBound : s * l n ≤ (l n)^4 := by
    have hMax' : s ≤ (l n)^3 := by rw [← Real.rpow_natCast]; exact hMax hBound
    simpa only [← pow_succ] using mul_le_mul_of_nonneg_right hMax' hl₀.le
  have hRBound : R n ≤ (l n)^4 := calc
    _ ≤ (l n)^(41/100:ℝ) := hRange.2.1
    _ ≤ (l n)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)
    _ = _ := Real.rpow_natCast (l n) 4
  have hTop' : E.graphBound (↑(p+1 : ℕ)) (v n) ((2*D n)*((l n)^4)^(p+1)) := by
    obtain ⟨z,hz,hzN⟩ := hTop
    exact ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hRange.1) hRBound _) (by positivity))⟩
  have hPair' : 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ (l n)^4 := by
    have hs₀ : 0 ≤ s := by dsimp only [s]; positivity
    exact hPair.le.trans ((le_mul_of_one_le_right hs₀ hl₁).trans hsBound)
  have hSqrt : Real.sqrt (s * (l n)^(1:ℝ)) ≤ Real.sqrt ((l n)^4) :=
    Real.sqrt_le_sqrt (by rwa [Real.rpow_one])
  obtain ⟨a,err,ha,he,heHigh⟩ := hPower hl₀ (one_le_pow₀ hl₁) hg hPair'
    hValid₁ (hNorm₁.trans hSqrt) hValid₂ (hNorm₂.trans hSqrt)
    (hRange.2.2.trans (le_mul_of_one_le_left hD (by norm_num))) hTop'
  obtain ⟨w,e,hw,he',heNorm⟩ := hGraph hGap.1 hGap.2
  change Graph E.operator (U (v n)) w at hw
  change Graph E.operator (F.radial (U (v n))) (F.radial w + e) at he'
  have hNorm : ‖err‖ ≤ ((l n)^(j+2))⁻¹ * D n := by
    rw [softEnergy_insertion_norm U F.radial ha he hw he']
    exact heNorm
  obtain ⟨z,hz,hzN⟩ := heHigh
  have hHigh : ‖z‖ ≤ (l n)^j * D n := by
    refine hzN.trans ?_
    have hC' : (2*C) * (l n)⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one hl₀]
    calc
      _ = ((2*C)*(l n)⁻¹) * ((l n)^j * D n) := by dsimp only [j]; rw [pow_mul]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hC'
  obtain ⟨q,hq,hqN⟩ := powerMidpoint hE (Nat.cast_nonneg p)
    ((powerZero E err err).mpr rfl) hz
  rw [show (0 + (p:ℝ))/2 = (m:ℝ) by dsimp only [p]; push_cast; ring] at hq
  have hMid : ‖q‖ ≤ (l n)⁻¹ * D n := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc
      _ ≤ ‖err‖ * ‖z‖ := hqN
      _ ≤ (((l n)^(j+2))⁻¹ * D n) * ((l n)^j * D n) :=
        mul_le_mul hNorm hHigh (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  right
  refine ⟨rfl, rfl, ?_⟩
  intro a' ha'
  have hU : fittedDisplacement (x := before c σ) completedSectors (L (φ n)) (b (φ n)) (y (φ n)) = U :=
    fittedDisplacement_eq_soft (x := before c σ) completedSectors hb _
  rw [hU] at ha' ⊢
  have hEq : a' = a := U.injective (graphUnique ha' ha)
  rw [hEq]
  refine ⟨err,he,q,hq,hMid.trans ?_⟩
  calc
    _ ≤ (l n)^(-31/32:ℝ) * D n := by
      rw [← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)) hD
    _ ≤ (l n)^(-31/32:ℝ) * R n * D n :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hRange.1) hD

end QG.Scalar.Fields
