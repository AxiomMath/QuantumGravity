import QG.Scalar.Fields.Newton.Readings.HighArcAt
import QG.Scalar.Fields.Newton.Evolution.HighLiveCover
import QG.Scalar.Fields.Newton.Cubic.HighOrbitLabels

/-! The derivative on the installed radial graph along any family of
intermediate dates. One scalar and one list work at all precisions. -/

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
set_option maxHeartbeats 2600000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {L b d₀ : ℕ → ℝ} {B : ℕ → Finset ℕ} {t : ℝ}
    {y D : ℕ → ℝ → Amp} {a : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (h : HighExpansion c (uIcc 0 t) L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) a U Q)
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hy : ∀ᶠ n in atTop, ∀ s, SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)))
    (hd : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n) (a n) q (D n q))
    (hLive : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t,
      let d := L n * xNorm 0 (y n q)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n))
    (hCover : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighRadialCover S R₀
      (L n) (y n q) (a n (toAmp c (y n q))) ε)
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n*a n (toAmp c (y n q)))
    {θ : ℕ → ℝ → ℝ}
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) t (y n)
      (fun q => highVelocity c (L n) (y n q) (D n q))
      (fun q => highAction c (L n) (y n q) (a n (toAmp c (y n q)))) (θ n))

include R₀ hFlat h hL hb hEntry hy hd hLive hθ

section
include hCover

theorem high_arc_step_cover {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ uIcc 0 t)
    {R C : ℕ → ℝ} {z : ℕ → CoreJ}
    (hz : BroadInputs (base c) (L ∘ φ) R C (fun n => (z n).val))
    {v : ℕ → ℝ → completedHilbert.E}
    (hv : ∀ᶠ n in atTop, v n (q n) = (z n).val ∧
      HasDerivAt (v n) ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) •
        ((highFreeEnergy c + Q (φ n) (q n)) (z n)).val) (q n))
    (s : ℕ → ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, let l := L (φ n)
      let W (u : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(l*u)*c.hbar)
      let Z := broadArcFlow c l (y (φ n)) (θ (φ n)) W
      let T : Op completedHilbert := l⁻¹ • ∑ i ∈ B (φ n), trial.stages.rows S.design i
      let f := y (φ n) (q n)
      let e := highJetError c l f T (a (φ n) (toAmp c f)) (U (φ n) (q n)) (Q (φ n) (q n)) (z n)
      ∃ r : completedHilbert.E, ‖r‖ ≤ l * ((l^k)⁻¹*C n) ∧
        HasDerivAt (fun u => Z u (s n) (v n u))
          (Z (q n) (s n) ((-(Complex.I * ((-1/c.hbar:ℝ):ℂ))) • (e + r))) (q n) := by
  obtain ⟨hLabels,hI⟩ := high_orbit_labels hL hb hEntry hy R₀.d.windows hφ q
  have hStep := high_live_cover S trial R₀ hFlat (d₀ := d₀) h hL hφ
    (.of_forall hq) hLabels hI
    ((hφ.eventually hLive).mono fun n hn => hn _ (hq n))
    (fun ε hε => (hφ.eventually (hCover ε hε)).mono fun n hn => hn _ (hq n)) hz k
  filter_upwards [hStep, hv, hφ.eventually hy, hφ.eventually hd, hφ.eventually (h.arc_line hd),
    hφ.eventually hθ, (hL.comp hφ).eventually_gt_atTop 0] with n hn hv hy hd hLine hPhase hPos
  intro l W Z T f e
  have hl : 0 < l := hPos
  have hf (u : ℝ) := (hy u).2
  have hw (u : ℝ) := (hEntry (fun _ => u)).input.weighted (φ n) 1
  obtain ⟨_,hD⟩ := hLine _ (hq n)
  obtain ⟨hVel,hWeight,hDer⟩ := (hd _ (hq n)).labels (hy _).1 hf hw hD
  obtain ⟨w,g,hFree,hG,hErr⟩ := hn
  obtain ⟨r,hr,hDiff⟩ := high_arc_derivative F hl (hq n) (hy _).1 hf hD hVel hWeight hDer
    hPhase hv.1 hv.2 T hFree hG (s n)
  refine ⟨r,hr.trans (mul_le_mul_of_nonneg_left ?_ hl.le),hDiff⟩
  let u : completedHilbert.E := pulseLabFrame (base c) completedSectors l (l • toAmp c f) (z n).val
  let row (i : ℕ) : Op completedHilbert := trial.stages.rows S.design i
  have hSum : l • T u = ∑ i ∈ B (φ n), row i u := by
    change ((l • (l⁻¹ • ∑ i ∈ B (φ n), row i)) : Op completedHilbert) u = _
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, sum_apply]
  change ‖g - F.radial (w + l • T u)‖ ≤ _
  rw [hSum]
  exact hErr

end

include hGap

theorem high_arc_step {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ uIcc 0 t)
    {R C : ℕ → ℝ} {z : ℕ → CoreJ}
    (hz : BroadInputs (base c) (L ∘ φ) R C (fun n => (z n).val))
    {v : ℕ → ℝ → completedHilbert.E}
    (hv : ∀ᶠ n in atTop, v n (q n) = (z n).val ∧
      HasDerivAt (v n) ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) •
        ((highFreeEnergy c + Q (φ n) (q n)) (z n)).val) (q n))
    (s : ℕ → ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, let l := L (φ n)
      let W (u : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(l*u)*c.hbar)
      let Z := broadArcFlow c l (y (φ n)) (θ (φ n)) W
      let T : Op completedHilbert := l⁻¹ • ∑ i ∈ B (φ n), trial.stages.rows S.design i
      let f := y (φ n) (q n)
      let e := highJetError c l f T (a (φ n) (toAmp c f)) (U (φ n) (q n)) (Q (φ n) (q n)) (z n)
      ∃ r : completedHilbert.E, ‖r‖ ≤ l * ((l^k)⁻¹*C n) ∧
        HasDerivAt (fun u => Z u (s n) (v n u))
          (Z (q n) (s n) ((-(Complex.I * ((-1/c.hbar:ℝ):ℂ))) • (e + r))) (q n) :=
  high_arc_step_cover S trial R₀ hFlat h hL hb hEntry hy hd hLive
    (fun _ _ => hGap.mono fun _ hn q hq => Or.inl (hn q hq)) hθ hφ hq hz hv s k

end QG.Scalar.Fields
