import QG.Scalar.Dynamics.Einstein.Transport.OrbitRestart
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExactProbe
import QG.Scalar.Dynamics.Einstein.Transport.OrbitCap

/-! `sp:II:dy:fit-theorem`. The same small caps control the positive and vanishing tangent
tests for the restricted background, uniformly in the cut and the marked history. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open MeasureTheory Witness QG.Approximation
open QG.Scalar.Geometry (solveEinsteinFlow)
open private physical_eq from QG.Scalar.Geometry.Flow.EinsteinTransport

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}

/-- The fixed Einstein variation in physical amplitude coordinates. -/
def orbitVariation (c : Constants) (u : Amp) (t : ℝ) (g : Amp) : Amp :=
  toAmp c ((solveEinsteinFlow c).tangent u (toEnergy c g) t)

structure OrbitTransport (e : Canonical.Background X) (T : History → Tangent) : Prop where
  cap : OrbitCap e
  stable : OrbitStability e
  directions : OrbitDirections e T
  initial : ∀ {u g}, SmoothEnergy u → xNorm 6 u ≤ e.small → ScalarModel.Annular g →
    orbitVariation c u 0 g =ᵐ[volume] g
  positive : ∀ {U : Set History} {L : ℕ → ℝ} {d h : ℕ → History} {i : ℕ}
      {a : ℕ → Amp} {u : Amp} {t : ℝ},
    Canonical.GoodFamily e U → OrbitRestart e U L d h i a u t → 0 < xNorm 6 u →
    ∃ (R : ℕ → Tangent) (K : ℝ), (∀ n, TangentBound K (R n)) ∧
      (∀ n g, Amplitude g → (R n).direct (suffixLabel T h i n g) =ᵐ[volume]
        suffixLabel T h (i+1) n g) ∧
      ∀ g, ScalarModel.Annular g → Amplitude (orbitVariation c u t g) ∧
        Tendsto (fun n => normAmp ((R n).direct g - orbitVariation c u t g)) atTop (𝓝 0)

theorem registered_orbit_transport (c : Constants) :
    ∃ δ > 0, ∃ τ > 0, ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon),
      cap ≤ δ → horizon ≤ τ → ∀ {P : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
      (o : OperatingData completedHilbert), OrbitTransport (D.background F p o) D.S := by
  let G := solveEinsteinFlow c
  obtain ⟨δ,hδ,τ,hτ,hDir⟩ := registered_orbit_directions c
  obtain ⟨d₁,hd₁,τ₁,hτ₁,hCap⟩ := registered_orbit_cap c
  obtain ⟨r,hr,_,hC⟩ := orbit_tangent_control G
  obtain ⟨d₀,hd₀,_,τ₀,hτ₀,_,K,_,hMatched⟩ := orbit_matched_suffix G
  refine ⟨min (min δ d₁) (min d₀ (r/2)),lt_min (lt_min hδ hd₁) (lt_min hd₀ (half_pos hr)),
    min (min τ τ₁) (min τ₀ (G.time/4)),lt_min (lt_min hτ hτ₁)
      (lt_min hτ₀ (div_pos G.sizes.2.1 (by norm_num))),?_⟩
  intro r₀ cap horizon D hcap htime P m F p o
  let e := D.background F p o
  have hs := registered_orbit_stability D F p o
  have hSmall : e.small ≤ min d₀ (r/2) := D.size_le.trans (hcap.trans (min_le_right ..))
  have hTime : e.time ≤ min τ₀ (G.time/4) := D.time_le.trans (htime.trans (min_le_right ..))
  have hδ' : 2 * e.small ≤ r := by
    linarith only [hSmall.trans (min_le_right ..)]
  have hτ' : 4 * e.time ≤ G.time := by
    linarith only [hTime.trans (min_le_right ..)]
  have hSize := le_min_iff.mp (hcap.trans (min_le_left ..))
  have hHorizon := le_min_iff.mp (htime.trans (min_le_left ..))
  refine ⟨hCap D hSize.2 hHorizon.2 F p o,hs,hDir D hSize.1 hHorizon.1 F p o,?_,?_⟩
  · intro u g hu hSize hg
    have hSmall' : e.small ∈ Ioc 0 r :=
      ⟨e.positive.2.1,by linarith only [hδ',e.positive.2.1]⟩
    have hv := orbit_annular_core c hg
    obtain ⟨⟨_,hI⟩,_⟩ := hC (A := {u}) (M := fun m => xNorm m u) hSmall'
      (by rintro _ rfl; exact ⟨hu,hSize⟩) (by rintro _ rfl _; exact le_rfl)
      (by rw [image_singleton]; exact isCompact_singleton) hv
    exact (physical_eq c ((hI u (mem_singleton _)).initial _ hv.1)).trans (toAmp_toEnergy c g)
  intro U L d h i a u t hU b hu
  have hReg (n : ℕ) := regularMark e (regular_of_goodFamily e hU (b.member n)) (b.marked n)
  choose R hR _ hNext hActive _ using fun n =>
    hMatched e D.flow (hSmall.trans (min_le_left ..)) (hTime.trans (min_le_left ..))
      D.linearizes (hReg n) i
  refine ⟨R,K,hR,hNext,fun g hg => ?_⟩
  exact orbit_exact_probe hs hC hδ' hτ' hU b.member b.marked b.live b.smooth hu b.size
    b.time b.exactLimit b.date (R := R) (fun n v hv => (hActive n (b.live n) v hv).1) hg

end QG.Scalar.Dynamics.Einstein
