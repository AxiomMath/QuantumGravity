import QG.Scalar.Fields.Newton.Evolution.HighLiveRadial
import QG.Scalar.Fields.Newton.Evolution.HighInactiveLive
import QG.Scalar.Fields.Newton.Evolution.HighRadialCover
import QG.Scalar.Dynamics.Radiation.Profiles.BroadNearSum

/-! The fitted graph on the original sequence. Only the pointwise
graph estimate is tested on subsequences. The live rows, equivalent
free graph and original frame are the same on both parts. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- The installed energy acts by the free graph plus the selected
rows to every inverse power, even for dates alternating between
the spectral margin and the inactive cut. -/
theorem high_live_cover {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {I : Set ℝ} {L d₀ : ℕ → ℝ} {y : ℕ → ℝ → Amp} {B : ℕ → Finset ℕ}
    {t : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) t U Q)
    (hL : Tendsto L atTop atTop) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    (hI : BroadIntervals c R₀.d.windows (L ∘ φ) (fun n => y (φ n) (s n)))
    (hLive : ∀ᶠ n in atTop,
      let l := L (φ n)
      let d := l * xNorm 0 (y (φ n) (s n))^2
      l^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ (φ n) ∧ d ∈ Icc (31/32*d₀ (φ n)) (33/32*d₀ (φ n)) ∧
        HighLive (c.mass*S.blocks.a) (d₀ (φ n)) (B (φ n)))
    (hCover : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, HighRadialCover S R₀ (L (φ n)) (y (φ n) (s n))
      (t (φ n) (toAmp c (y (φ n) (s n)))) ε)
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hv : BroadInputs (base c) (L ∘ φ) R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let l := L (φ n)
      let f := toAmp c (y (φ n) (s n))
      let u : (before c σ).H.E := pulseLabFrame (base c) completedSectors l (l • f) (v n)
      let rows : completedHilbert.E :=
        ∑ i ∈ B (φ n), (trial.stages.rows S.design i : Op completedHilbert) u
      ∃ (w : completedHilbert.E) (z : (before c σ).H.E), Graph (base c).F.energy.operator u w ∧
        Graph (before c σ).F.energy.operator (F.radial u) z ∧
        ‖z - F.radial (w + rows)‖ ≤ (l^k)⁻¹*D n := by
  by_contra hFail
  obtain ⟨ψ,hψ,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp hFail)
  let sep (n : ℕ) :=
    let l := L (φ n)
    let z := y (φ n) (s n)
    ‖l • flux z‖ + 2*l^(9/10:ℝ) ≤ l*xNorm 0 z^2 + l*t (φ n) (toAmp c z)
  by_cases hSep : ∀ᶠ n in atTop, sep (ψ n)
  · have hψ' := hψ.tendsto_atTop
    have hGraph := high_live_radial S trial R₀ hFlat (d₀ := d₀) h hL (hφ.comp hψ')
      (s := s ∘ ψ) (hψ'.eventually hs) (hy.comp hψ') (hI.comp hψ') (hψ'.eventually hLive)
      hSep (hv.comp hψ') k
    obtain ⟨n,hn⟩ := hGraph.exists
    exact bad n hn
  obtain ⟨ρ,hρ,near⟩ := extraction_of_frequently_atTop (not_eventually.mp hSep)
  let χ := ψ ∘ ρ
  have hχ : Tendsto χ atTop atTop := (hψ.comp hρ).tendsto_atTop
  let z (n : ℕ) := y (φ (χ n)) (s (χ n))
  let l := (L ∘ φ) ∘ χ
  have miss (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, HighInactiveRows S R₀ ∧
        l n*xNorm 0 (z n)^2 - ‖l n • flux (z n)‖ ≤ (l n)^(95/100:ℝ) ∧
        xNorm 1 (z n) ≤ ε := by
    filter_upwards [hχ.eventually (hCover ε hε)] with n hn
    exact Or.resolve_left hn (near n)
  have small : Tendsto (fun n => xNorm 1 (z n)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ ha => .of_forall fun _ => ha.trans_le (xNorm_nonneg 1 _),?_⟩
    intro ε hε
    filter_upwards [miss (ε/2) (half_pos hε)] with n hn
    exact hn.2.2.trans_lt (half_lt_self hε)
  have bounds := hy.comp hχ
  have labels : BroadLabels c l z := ⟨bounds.smooth,bounds.bounded,small,bounds.size⟩
  have inactive := miss 1 one_pos
  obtain ⟨_,graph,_⟩ := inactive.exists
  have hGraph := graph trial hFlat
    (d₀ := d₀ ∘ φ ∘ χ) (B := B ∘ φ ∘ χ) ((hL.comp hφ).comp hχ)
    labels (hI.comp hχ) (hχ.eventually hLive) (inactive.mono fun _ hn => hn.2.1) (hv.comp hχ) k
  obtain ⟨n,hn⟩ := hGraph.exists
  exact bad (ρ n) hn

end QG.Scalar.Fields
