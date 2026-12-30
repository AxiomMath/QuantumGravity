import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadSupport
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow
import QG.Scalar.Laboratory.Newton.Flow.NewtonTrialCentres

/-! A single finite energy on a neighbourhood of the whole signed
trajectory. The near list may change as the state moves. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (xNorm_add_le)
open Geometry.Dirichlet (freeSpace amplitude_norm_of_X x_sub)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Fixed through the entire flight, including when a mass factor vanishes. -/
def newtonPhysicalEnergy {L : ℝ} (hL : 0 < L) (I : Finset ℕ) (u : ↥freeSpace) : ℝ :=
  strongFree u + ∑ i ∈ I, newtonPhysicalRow d P hL i u

/-- A neighbourhood on which the finite Hamiltonian is exactly the
registered scalar on every smooth label, with a physical flux gap.
All the individual row equalities also hold at nearby X₂ inputs. -/
def NewtonPhysicalFlight (Q : Set Amp) : Prop :=
  ∃ ρ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ I : Finset ℕ,
    ∀ p ∈ Q, ∀ {f : Amp}, Amplitude f →
      (∀ n, Amplitude (weightAmp (labelWeight n) f)) →
      ∀ hy : X 2 (toEnergy c f), xNorm 2 (toEnergy c f - p) ≤ ρ →
      let y := toEnergy c f
      let e := normAmp y ^ 2
      let H := newtonPhysicalEnergy d P hL I
      ∃ J : Finset ℕ, J.card ≤ 5 ∧ J ⊆ I ∧
        (∀ i, i ∈ J ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) ∧
        ‖flux y‖ < H (trialStrongPoint hy) ∧ |H (trialStrongPoint hy)| ≤ min B L ∧
        ∀ {g : Amp}, Amplitude g → ∀ hg : X 2 (toEnergy c g),
          xNorm 2 (toEnergy c g - p) ≤ 2 * ρ → normAmp (toEnergy c g)^2 ∈ Icc (e/2) (2*e) →
          (∀ i, newtonSignedValue d P g L i = newtonPhysicalRow d P hL i (trialStrongPoint hg)) ∧
          (∀ i ∉ J, newtonPhysicalRow d P hL i (trialStrongPoint hg) = 0) ∧
          H (trialStrongPoint hg) = normAmp (toEnergy c g)^2 + ∑ i ∈ J, newtonSignedValue d P g L i

/-- The Planck margin and the two ordered plateaux come from the same
seven parameters and the same signed reference curve. -/
theorem newton_physical_flight
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {C : Chart c} (e : Canonical.Evolution C) (T : History → Tangent) (δ : ℝ) :
    NewtonTrialFits e T δ (fun z _ t => NewtonPhysicalFlight d P (newtonTrialCentres e z t)) := by
  let r := Real.sqrt (c.mass*a)/(4*(1+c.length^2))
  let R := min (r/2) (Real.sqrt (c.mass*a)/8)
  have hma : 0 < c.mass*a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < R := lt_min (half_pos hr) (by positivity)
  intro v q f V hCal
  filter_upwards [newton_trial_centres d P G hP hC ha hSmall hb hslow hℓ S hFree e T δ hR
    v q f V hCal] with a₁ good
  intro hα ht z h hz he
  obtain ⟨hQ,hCompact,hBounds,hCone⟩ := good hα ht z h hz he
  obtain ⟨u,hu,rows⟩ := newton_physical_row d P hb hℓ hQ hCompact
    (fun p hp => (hBounds p hp).1)
  obtain ⟨v₀,hv₀,B,hB,sum⟩ := newton_signed_sum d P hP hC hSmall hb hℓ S hFree hQ hCompact
    (fun p hp => ⟨(hBounds p hp).2.1,(hBounds p hp).2.2.trans (min_le_right _ _)⟩) hCone
  obtain ⟨lo,hlo,hi,hhi,w,hw,range⟩ := newton_energy_range hQ hCompact
  let ρ := min (min v₀ w) (min (u/2) (r/4))
  have hρ : 0 < ρ := lt_min (lt_min hv₀ hw) (lt_min (half_pos hu) (by positivity))
  have hρv : ρ ≤ v₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρw : ρ ≤ w := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨hρu,hρr⟩ := le_min_iff.mp (show ρ ≤ min (u/2) (r/4) from min_le_right _ _)
  refine ⟨ρ,hρ,B,hB,?_⟩
  filter_upwards [rows,sum] with L row price hL
  obtain ⟨I,_,support⟩ := newton_dyad_support d P hL hhi
  refine ⟨I,?_⟩
  intro p hp f₀ hf hfW hy near y E H
  have hpX := (hBounds p hp).2.1
  have hDist := (amplitude_norm_of_X (x_sub hy hpX)).2.trans near
  have hRange := range _ hp (amplitude_norm_of_X hy).1 (hDist.trans hρw)
  have hE : 0 < E := hlo.trans_le hRange.1
  obtain ⟨J,hCard,hJ,gap,cap⟩ := price _ hp hf hfW hy (near.trans hρv)
  obtain ⟨hJI,ignore⟩ := support f₀ hE hRange.2 hJ
  have exactRow {g : Amp} (hg : Amplitude g) (hX : X 2 (toEnergy c g))
      (hNear : xNorm 2 (toEnergy c g - p) ≤ 2*ρ)
      (hSize : normAmp (toEnergy c g)^2 ∈ Icc (E/2) (2*E)) :
      (∀ i, newtonSignedValue d P g L i = newtonPhysicalRow d P hL i (trialStrongPoint hX)) ∧
      (∀ i ∉ J, newtonPhysicalRow d P hL i (trialStrongPoint hX) = 0) ∧
      H (trialStrongPoint hX) = normAmp (toEnergy c g)^2 + ∑ i ∈ J, newtonSignedValue d P g L i := by
    have hd := x_sub hX hpX
    have hsize : xNorm 2 (toEnergy c g) ≤ r := by
      have hAdd := xNorm_add_le hd hpX
      rw [sub_add_cancel] at hAdd
      have hHalf : xNorm 2 p ≤ r/2 := (hBounds p hp).2.2.trans (min_le_left _ _)
      linarith only [hAdd,hNear,hρr,hHalf]
    have hClose := (amplitude_norm_of_X hd).2.trans (hNear.trans (by linarith only [hρu] : 2*ρ ≤ u))
    have eq := row hL _ hp hg hX hsize hClose
    obtain ⟨hZero,hSum⟩ := ignore g hSize.1 hSize.2
    refine ⟨eq,fun i hi => (eq i).symm.trans (hZero i hi),?_⟩
    unfold H newtonPhysicalEnergy
    rw [strongFree_weakNorm,weakNorm_physical,← hSum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (eq i).symm)
  have hEq := (exactRow hf hy (near.trans (by linarith only [hρ]))
    ⟨by change E/2 ≤ E; linarith only [hE],by change E ≤ 2*E; linarith only [hE]⟩).2.2
  refine ⟨J,hCard,hJI,hJ,?_,?_,fun hg hX => exactRow hg hX⟩
  · rw [hEq]
    exact gap
  · rw [hEq]
    exact cap

end QG.Scalar.Laboratory
