import QG.Scalar.Fields.Newton.Evolution.HighTimeSlope
import QG.Scalar.Fields.Newton.Evolution.HighTimeVertical
import QG.Scalar.Fields.Newton.Evolution.HighTimePrice
import QG.Scalar.Fields.Newton.Evolution.HighTimeResidual
import QG.Scalar.Fields.Newton.Evolution.HighTimeDifference
import QG.Scalar.Fields.Newton.Evolution.HighTimeLine
import QG.Scalar.Fields.Newton.Evolution.HighLinearStep
import QG.Scalar.Fields.Newton.Evolution.HighLiveCover
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTimeSteps

/-! Raw upper time insertion for the installed signed bank. The remainder
is small in the comoving graph on uncut broad columns. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open Scattering.RadialRegistration (base before)
open Canonical
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hRadial : ClosingListHomogeneous (x := before c σ) F.radial d₁)
    (hRadialInv : ClosingListHomogeneous (x := before c σ) F.radial.symm d₁)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial.symm univ n n)
    {L b d₀ : ℕ → ℝ} {B : ℕ → Finset ℕ} {y g : ℕ → Amp} {a : ℕ → Amp → ℝ}
    {U Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (h : HighExpansion c {0} L (fun n _ => y n)
      (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) a U Q)
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y) (hI : BroadIntervals c R₀.d.windows L y)
    (hLive : ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      L n^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n))
    (hGap : ∀ᶠ n in atTop, ‖L n • flux (y n)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n)^2 + L n*a n (toAmp c (y n)))
    (hCover : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      HighRadialCover S R₀ (L n) (y n) (a n (toAmp c (y n))) ε)
    (hG : ∀ᶠ n in atTop, X 2 (g n) ∧ ∀ z : Label, let u := amplitude c.hbar z
      HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
        (2 * (pairAmp (g n) (toEnergy c u)).re) 0)

include R₀ hFlat hd₁ hRadial hRadialInv hOrders h hL hb hy hI hLive hCover hG in
/-- The radial cover supplies the graph on all selected dates for the
same directional tests and time insertion. -/
theorem high_live_time_cover :
    BroadTimeSteps F completedSectors L b y (fun n => y n + g n)
      (fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))) := by
  obtain ⟨d,K,hLine,hBound⟩ := h.time_line hL
  intro φ hφ R D v hv m
  change ℕ → completedHilbert.E at v
  let l := L ∘ φ
  have hl : Tendsto l atTop atTop := hL.comp hφ
  have hDate : ∀ᶠ _ : ℕ in atTop, (0:ℝ) ∈ ({0}:Set ℝ) := .of_forall fun _ => mem_singleton _
  let j := 4*(2*(2*m)+1)+2
  let k := j+4
  obtain ⟨u,hu,_,hCut⟩ := high_incident_cut hl hv one_pos
  obtain ⟨w,hw,hJet⟩ := h.linear_step hL hφ (s := fun _ => 0) hDate (hy.comp hφ)
    hv u hu hCut (1/64) (by norm_num) k
  have hGraph := high_live_cover S trial R₀ hFlat (d₀ := d₀) h hL hφ (s := fun _ => 0)
    hDate (hy.comp hφ) (hI.comp hφ) (hφ.eventually hLive)
    (fun ε hε => hφ.eventually (hCover ε hε)) hv k
  have hLinear := high_time_line hl hv hCut (f := fun n => toAmp c (y (φ n))) (a := a ∘ φ)
    (g := d ∘ φ) (B := fun n => U (φ n) 0) (K := K ∘ φ) (hφ.eventually hLine)
    (fun i => hφ.eventually (hBound i)) k (2*m)
  have hHigh := high_time_power hd₁ hRadial hRadialInv hOrders hl (hy.comp hφ) hv (2*m)
  filter_upwards [high_time_price hl hv hw m j, high_time_residual hl hv hw (2*m),
    hHigh,hGraph,hLinear,hJet,hφ.eventually hG,hφ.eventually hLine,
    (hy.comp hφ).smooth,hφ.eventually (h.scalar_price hL 1 one_pos),
    hl.eventually_gt_atTop 0,hφ.eventually hb]
    with n hMid hTop hHigh hGraph hLinear hJet hG hLine hSmooth hVal hPos hb
  intro hBand
  let f := toAmp c (y (φ n))
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (l n) (l n • f)
  let T : Op completedHilbert := ∑ i ∈ B (φ n), trial.stages.rows S.design i
  let t := a (φ n) f
  have hl₀ : 0 < l n := hPos
  have ht : |t| ≤ l n := by simpa only [t,f,l,Function.comp_apply,Real.rpow_one] using hVal 0 (mem_singleton _)
  obtain ⟨e,he,hMid⟩ := hMid hBand
  obtain ⟨p,hp,hNear,hpTop⟩ := hLinear
  obtain ⟨hg,hEq⟩ := high_time_slope hSmooth.1 hLine hG.1 hG.2
  obtain ⟨A,q,hq,hFree⟩ := high_time_vertical c hl₀ hSmooth.1 hSmooth.2 hg hLine.valid he hEq hp
  obtain ⟨e₀,err,he₀,hErr,hNorm⟩ := hHigh
  obtain ⟨u₀,z,hu₀,hz,hzN⟩ := hGraph
  change completedHilbert.E at e₀ err e
  let r := err - ((l n*t) • v n + (p+w n))
  have hR := hTop ht hNorm hpTop
  have hJet' : ‖T (V (v n)) - ((l n*t) • V (v n) + V ((U (φ n) 0 (u n)).val + w n))‖ ≤
      ((l n)^k)⁻¹ * D n := by
    have hT : l n • (((l n)⁻¹ • T) (V (v n))) = T (V (v n)) := by
      change (l n • ((l n)⁻¹ • T) : Op completedHilbert) (V (v n)) = _
      rw [smul_smul,mul_inv_cancel₀ hl₀.ne',one_smul]
    rw [← hT]
    exact hJet
  have hSmall : ‖r‖ ≤ 3 * ((l n)^k)⁻¹ * D n := by
    rw [mul_assoc]
    refine high_time_difference (H := completedHilbert) (E := (base c).F.energy) F.radial V
      he₀ hErr hu₀ hz ?_ hJet' hNear
    dsimp only [T]
    erw [sum_apply]
    exact hzN
  have hEq₀ : e₀ = (l n*xNorm 0 (y (φ n))^2) • v n + ((l n)⁻¹ • e + (q-p)) :=
    V.injective (graphUnique he₀ hFree)
  have hEq₁ : e₀ + err = (l n * (xNorm 0 (y (φ n))^2 + t)) • v n + q +
      ((l n)⁻¹ • e + w n + r) := by
    rw [hEq₀,mul_add,add_smul]
    dsimp only [r]
    abel
  left
  refine ⟨A,?_⟩
  intro q' hq'
  have hU : fittedDisplacement (x := before c σ) completedSectors (L (φ n)) (b (φ n))
      (y (φ n)) = V := fittedDisplacement_eq_soft (x := before c σ) completedSectors hb _
  rw [hU,graphUnique hq' hq]
  refine ⟨_,?_,hMid r hSmall hR⟩
  erw [hEq₁] at hErr
  exact hErr

include R₀ hFlat hd₁ hRadial hRadialInv hOrders h hL hb hy hI hLive hGap hG in
/-- A single directional test of the scalar interaction per Schwartz
label identifies the time insertion. All cutoff, moment and power
estimates are on the selected field. -/
theorem high_live_time :
    BroadTimeSteps F completedSectors L b y (fun n => y n + g n)
      (fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))) :=
  high_live_time_cover S trial R₀ hFlat hd₁ hRadial hRadialInv hOrders h hL hb hy hI hLive
    (fun _ _ => hGap.mono fun _ h => Or.inl h) hG

end QG.Scalar.Fields
