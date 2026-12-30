import QG.Scalar.Measurements.Stations.Pulses.StationPulseMoving
import QG.Scalar.Measurements.Stations.Pulses.StationPulsePhysical
import QG.Scalar.Measurements.Stations.Pulses.StationPulseSample

/-! A finite table for the actual moving cut on both sharp columns. -/

noncomputable section
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open QG.Boson QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem pulseDatesRank {ι : Type} {I : Finset ι} {M B d : ℝ}
    (hI : (I.card:ℝ) ≤ M*d) (hB : 24*M ≤ B) (hd : 0 ≤ d)
    {n r : ℕ} (hn : n ≤ 12) (hr : r ≤ n*Fintype.card (AxisIndex ↥I)) : (r:ℝ) ≤ B*d := by
  have h := hr.trans (Nat.mul_le_mul_right _ hn)
  simp only [AxisIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h
  have h' : (r:ℝ) ≤ 12*((I.card:ℝ)*2) := by exact_mod_cast h
  linarith only [h', hI, mul_le_mul_of_nonneg_right hB hd]

/-- For any finite sample set on the chart, the cut uses its true
time-dependent return and battery. The first variation is the difference
of the two shifted pullbacks, also on coherent bare superpositions. -/
theorem stationPulseDates {M : ℝ} (hM : 1 ≤ M) :
    ∃ L ≥ M, ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {ι Key : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι}
      {R : Columns lab.equipment (StationNumberLabel ι Key)}
      {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H} {O : Op lab.H} {cap : ℕ}
      {g : ℝ → AxisIndex ↥I → Amp} {l : ℝ} {H D H' Y : Hilbert}
      (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
      x.θ.boundary = sh.boundary sectors basis →
    StationPulseRow (lab := lab) T R I key F O cap → StationPulseWait lab R l →
    ∀ (J : Split lab.H H Y) (Q : Split x.H H' Y) (B : Split lab.equipment D Y),
      (∀ A, Q.left.pull A = J.left.pull (lab.split.left.pull A)) →
      (∀ A, B.left.pull A = J.left.pull (lab.split.right.pull A)) →
    ∀ (a t : ℝ) (U : Return lab T I g) (U' : ∀ s, Return lab T I (fun _ => g s))
      (dates : Finset ℝ), 0 ∈ dates →
    ∀ {d σ ω ε : ℝ}, 1 ≤ d → 0 < σ → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      σ*ω*d ≤ M → M*(ω*σ) ≤ 1 → 8*M^3*(M*(ω*σ)) ≤ 1/2 →
      (I.card:ℝ) ≤ M*d → L*d ≤ (cap:ℝ) →
    ∀ (C : Central (w := w) lab g)
      (E : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ),
      let A := C.position
      let D₁ := C.velocity
      (∀ i, C.ambient (i,true) = Complex.I • C.ambient (i,false)) →
      (∀ s, Shift (fun i => g s (i,false)) (fun i => g s (i,true))) →
      symplecticAdjoint A * D₁ + symplecticAdjoint D₁ * A = 0 →
      symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D₁ * D₁ = 0 →
      ‖A‖ ≤ M → ‖D₁‖ ≤ M*ω → ‖E‖ ≤ M*ω^2 →
      (∀ s ∈ dates, let ρ := ω * |s|
        |s| ≤ σ ∧ ∃ X : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ,
          (∀ j, g s j =ᵐ[volume] ∑ i, X i j • C.ambient i) ∧ ‖X‖ ≤ M ∧
          ‖X-A‖ ≤ M*ρ ∧ ‖X-A-s • D₁‖ ≤ M*ρ^2 ∧ ‖X-A-(s • D₁+s^2 • E)‖ ≤ M*ρ^3) →
    ∀ {α : Type} [Fintype α] {Z K' : Hilbert} (T₀ : (α → ℕ) → K'.E → Z.E)
      (r : AxisIndex α → Module.End ℂ Z.E),
      let E₀ := stationMomentCore T₀
      StationMomentLadder T₀ r → (∀ i v, v ∈ E₀ → r i v ∈ E₀) →
    ∀ (W : Matrix (AxisIndex α) (AxisIndex α) ℝ) (V : Bool → Unitary Z Y)
      (P : Bool → Matrix (AxisIndex α) (AxisIndex (Fin C.modes)) ℝ)
      (N : Bool → Matrix (AxisIndex α) (AxisIndex ↥I) ℝ) (e : Bool → ℝ) (δ : ℝ),
      let F₀ := stationWaitedExchange J U F l a t
      let O' := fun s => stationWaitedCut J (U' s) O l a (t+s)
      let H₀ := fun i => P i*C.coefficient*(P i)ᵀ
      let μ := fun i => e i+δ
      let X := (2:ℂ)⁻¹ • (stationMomentShift r (H₀ false) (μ false) -
        stationMomentShift r (H₀ true) (μ true))
      ‖W‖ ≤ M → (∀ i, ‖P i‖ ≤ M) → (∀ i, ‖N i‖ ≤ M) →
      (∀ i v, F₀ (V i v) = V (!i) v) →
      (∀ i, StationFieldAxes (x := x) Q C.ambient E₀ r (V i) (P i)) →
      (∀ i, StationCountAxes R B I E₀ r (V i) (N i)) →
      (∀ i, ∀ v ∈ E₀, ∀ u, J.left.pull (unitaryOp (stationCopyBattery lab l 0 u))
        (V i v) = cis (-u*e i) • V i v) →
      (∀ i, |(H₀ i*W).trace - μ i| ≤ M*d*ω*ε) →
      C.coefficientᵀ = C.coefficient ∧
      ∃ m : ℝ, σ^2 * |m| ≤ K*ε^2 ∧ ∀ v, StationMomentControl E₀ r W 3 v M →
        let u := V false v
        let z := V false (X v)
        ∃ y p : Y.E, σ*‖z‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖p‖ ≤ K*ε^2 ∧
          σ^2*‖y - (m:ℂ) • u‖ ≤ K*ε^3 ∧
          ∀ s ∈ dates, StationPulseVariation F₀ (O' s) u z y p σ s (K*ε^3) := by
  obtain ⟨L,hL,hMove⟩ := stationPulseMoving hM
  let c₀ := (1/4:ℝ)*((2*M+M^3)*M)
  let c₁ := (1/4:ℝ)*((2*M+M^3)*M + 2*M^4)
  let c₂ := (1/4:ℝ)*stationPulseTransportCost M
  let B₀ := max (max L (24*M)) (max c₀ (max c₁ c₂))
  have hLB : L ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hMB := hL.trans hLB
  have hRank : 24*M ≤ B₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hc₀ : c₀ ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hc₁ : c₁ ≤ B₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc₂ : c₂ ≤ B₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨K,hK,hSample⟩ := stationPulseSample (hM.trans hMB)
  refine ⟨L,hL,K,hK,?_⟩
  intro c x w ι Key _ lab T R I key F O cap g l H D H' Y sh sectors basis hx row wait
    J Q B hQ hB a t U U' dates hzero d σ ω ε hd hσ hω hε hsmall hsize hscale hρ hClose hI hcap
    C E A D₁ hComplex hg h₁ h₂ hA hD hE hDates α _ Z K' T₀ r E₀ hT hr W V P N e δ F₀ O' H₀ μ X
    hW hP hN hFlip hField hIn hEnergy hMean
  have hs : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have hM₀ := zero_le_one.trans hM
  have hd₀ := zero_le_one.trans hd
  have hMean' (i : Bool) : |(H₀ i*W).trace - μ i| ≤ B₀*d*ω*ε :=
    (hMean i).trans (by gcongr)
  have hF : ∀ u, F₀ (F₀ u) = u := (row.cut U J wait a t).1
  obtain ⟨J₀,S,_,_,hS,hPhysical⟩ := stationPulsePhysical (T := T) sh sectors basis hx C
    hComplex (hg 0) E h₁ h₂
  let D₂ := stationPulseCoefficient (stationPulseJet A E + stationPulseBend A D₁)
  let H₂ := fun i => P i*D₂*(P i)ᵀ
  let Y₂ := stationPulseOddMatrix (H₀ false) (H₀ true) (H₂ false) (H₂ true)
  let m := (Y₂*W).trace
  have hAt (s : ℝ) (h : s ∈ dates) :
      C.coefficientᵀ = C.coefficient ∧ σ^2 * |m| ≤ K*ε^2 ∧
      ∀ v, StationMomentControl E₀ r W 3 v M →
        let u := V false v
        let z := V false (X v)
        let y := V false (stationMomentRaw r Y₂ v)
        let p := V false (X (X v))
        σ*‖z‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖p‖ ≤ K*ε^2 ∧
        σ^2*‖y - (m:ℂ) • u‖ ≤ K*ε^3 ∧ StationPulseVariation F₀ (O' s) u z y p σ s (K*ε^3) := by
    obtain ⟨ht,As,hAs,hAsNorm,hDiff,hLin,hQuad⟩ := hDates s h
    have hStep : M*(ω*|s|) ≤ M*(ω*σ) := by gcongr
    have hSmall := (mul_le_mul_of_nonneg_left hStep
      (show 0 ≤ 8*M^3 by positivity)).trans hClose
    obtain ⟨hm,hD₂,rm,rD,bm,bD,Y₃,hY₃,rY,bY,hX,_,G,U₀,hU,hCore,hRaw,hOp⟩ :=
      hPhysical s As (hg s) hAs M ω hM hω hA hAsNorm hD hE (hStep.trans hρ) hSmall hDiff hLin hQuad
    obtain ⟨G',W',hW',hData⟩ := hMove sectors hs row wait J Q B hQ hB a t s δ U (U' s)
      C.ambient As (stationAxis_valid C.symplectic) (stationAxis_valid (hg s)) hAs hAsNorm
      (stationMomentCore (fun n => J₀.V n)) S hS (C.coefficient + s • D₂ + s^2 • Y₃) hX
      hU hCore hRaw (hOp U (U' s) (unitaryOp F) (row.onLines U)) hd hε hsize hI hcap
    have hCol (i : Bool) := hData E₀ r hr (V i) (P i) (N i) (e i)
      (hP i) (hN i) (hField i) (hIn i) (hEnergy i)
    have hbm : ‖C.coefficient‖ ≤ B₀*ω := bm.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc₀ hω)
    have hbD : ‖D₂‖ ≤ B₀*ω^2 := bD.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _))
    have hbY : ‖Y₃‖ ≤ B₀*ω^3 := bY.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc₂ (pow_nonneg hω 3))
    have hCut (i : Bool) {n v b} (hv : StationMomentControl E₀ r W n v b) :
        ‖O' s (V i v) - W' (-s) (F₀ (W' s (V i v)))‖ ≤ 2*b*(B₀*ε)^n := by
      have hb := (norm_nonneg _).trans hv.base.2
      have hL₀ := hM₀.trans hL
      exact ((hCol i).2 W hW hv).trans (by gcongr)
    obtain ⟨hmBound,hSamples⟩ := hSample T₀ r hT hr W P C.coefficient D₂ Y₃ μ
      hd hσ hω hε hsmall hsize (hscale.trans hMB) ht (hW.trans hMB) (fun i => (hP i).trans hMB)
      hm hD₂ hY₃ (pulseDatesRank hI hRank hd₀ (by decide) rm)
      (pulseDatesRank hI hRank hd₀ (by decide) rD) (pulseDatesRank hI hRank hd₀ le_rfl rY)
      hbm hbD hbY hMean' V F₀ (O' s) hW' hF hFlip (fun i => (hCol i).1) hCut
    exact ⟨hm,hmBound,fun v hv => hSamples v (hv.mono hMB)⟩
  obtain ⟨hm,hmBound,hSamples⟩ := hAt 0 hzero
  refine ⟨hm,m,hmBound,?_⟩
  intro v hv
  obtain ⟨hx,hy,hz,hcenter,_⟩ := hSamples v hv
  exact ⟨V false (stationMomentRaw r Y₂ v), V false (X (X v)), hx,hy,hz,hcenter,
    fun s h => ((hAt s h).2.2 v hv).2.2.2.2⟩

end QG.Scalar.Measurements.Stations
