import QG.Scalar.Dynamics.Einstein.Transport.OrbitDirectImages
import QG.Scalar.Dynamics.Einstein.Transport.OrbitInverseImages
import QG.Scalar.Dynamics.Einstein.Transport.OrbitMatchedSuffix
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuffixFree
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuffixNet

/-! `sp:II:dy:fit-theorem`. Precompactness of the exact history directions and their signed
free approximation at vanishing restarts. Choose a single size and time cap before either
cut is installed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (AmpCore TangentBound tangentId regularMark xNorm_zero x_zero)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {F : Geometry.EinsteinFlow c} {r : ℝ}
    {d h : ℕ → History} {i : ℕ} {R : ℕ → Tangent}

open Witness QG.Approximation
open QG.Scalar.Geometry (solveEinsteinFlow)
open private common_length from QG.Scalar.Fields.Peierls.WaitRankCutoff
open private marked_length from QG.Scalar.Dynamics.Einstein.Fluctuations.FittedMarks

def OrbitDirections (e : Canonical.Background x) (T : History → Tangent) : Prop :=
  ∀ {U : Set History}, Canonical.GoodFamily e U → ∀ {d h : ℕ → History},
    (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    (∀ i f, Amplitude f → TotallyBounded (range fun n => ampLp (suffixLabel T h i n f))) ∧
    ∀ i, Tendsto (fun n => xNorm 6 (Canonical.restart e (h n) i)) atTop (𝓝 0) →
      FreeSuffix c T h i

theorem orbit_directions (F : Geometry.EinsteinFlow c) :
    ∃ δ > 0, ∃ τ > 0, ∀ {x : Realized c} (e : Canonical.Background x),
      e.flow = F.flow → e.small ≤ δ → e.time ≤ τ →
      OrbitStability e → ∀ {T : History → Tangent}, Canonical.Linearizes e T →
        OrbitDirections e T := by
  obtain ⟨r,hr,hrF,hC⟩ := orbit_tangent_control F
  obtain ⟨d₀,hd₀,_,τ₀,hτ₀,_,K,_,hMatched⟩ := orbit_matched_suffix F
  have hg : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  refine ⟨min d₀ (r / F.growth),lt_min hd₀ (div_pos hr hg),
    min τ₀ (F.time / F.growth / 2),lt_min hτ₀ (half_pos (div_pos F.sizes.2.1 hg)),?_⟩
  intro x e he hδ hτ hs T hT U hU d h hd hm
  obtain ⟨N,hN⟩ := common_length hU
  have hLen (n : ℕ) : (h n).length ≤ N := (marked_length (hm n)).trans_eq (hN _ (hd n))
  have hReg (n : ℕ) := regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)
  choose R hR hInv hDir hActive hIdle using fun i n =>
    hMatched e he (hδ.trans (min_le_left ..)) (hτ.trans (min_le_left ..)) hT (hReg n) i
  have hCore (i : ℕ) (v : Amp) (hv : AmpCore c v) :
      TotallyBounded (range fun n => ampLp ((R i n).inverse (toAmp c v))) :=
    orbit_inverse_images he hs ⟨hr,hrF⟩ hC (hδ.trans (min_le_right ..))
      (hτ.trans (min_le_right ..)) hU hd hm (hIdle i) v hv
      (fun n hn => (hActive i n hn v hv).2)
  have hNet := orbit_suffix_net (T := T) hLen hR hInv hCore
  refine ⟨hNet,fun i hz => orbit_suffix_free (hR i) (hDir i) hNet ?_⟩
  intro v hv
  exact orbit_direct_images he hs hr hC hU hd hm (hIdle i) hz v hv
    (fun n hn => (hActive i n hn v hv).1)

/-- Arbitrarily small simultaneous cut registration, with the actual
restricted history tangent for every common family and plan. -/
theorem registered_orbit_directions (c : Constants) :
    ∃ δ > 0, ∃ τ > 0, ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon),
      cap ≤ δ → horizon ≤ τ → ∀ {P : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
      (o : OperatingData completedHilbert), OrbitDirections (D.background F p o) D.S := by
  obtain ⟨δ,hδ,τ,hτ,h⟩ := orbit_directions (solveEinsteinFlow c)
  refine ⟨δ,hδ,τ,hτ,?_⟩
  intro r₀ cap horizon D hcap htime P m F p o
  exact h (D.background F p o) D.flow (D.size_le.trans hcap) (D.time_le.trans htime)
    (registered_orbit_stability D F p o) D.linearizes

end QG.Scalar.Dynamics.Einstein
