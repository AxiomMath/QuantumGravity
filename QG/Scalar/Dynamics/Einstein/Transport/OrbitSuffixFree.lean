import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuccessor
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDirectNet

/-! Free flight comparison on two successive exact suffixes. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (AmpCore TangentBound)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open private amplitude_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Core convergence of the exact step tangents gives free flight on the
moving suffixes when their amplitude ranges are totally bounded. -/
theorem orbit_suffix_free {c : Constants} {T : History → Tangent} {h : ℕ → History} {i : ℕ}
    {K : ℝ} {R : ℕ → Tangent} (hR : ∀ n, TangentBound K (R n))
    (hDir : ∀ n f, Amplitude f → (R n).direct (suffixLabel T h i n f) =ᵐ[volume]
      suffixLabel T h (i+1) n f)
    (hNet : ∀ j f, Amplitude f → TotallyBounded (Set.range fun n => ampLp (suffixLabel T h j n f)))
    (hCore : ∀ v, AmpCore c v → Tendsto (fun n => normAmp
      ((R n).direct (toAmp c v) - freeFlight (waitTime (h n) i) (toAmp c v))) atTop (𝓝 0)) :
    FreeSuffix c T h i := by
  intro f hf
  have hSuffix (j n : ℕ) : Amplitude (suffixLabel T h j n f) :=
    mapValid (T ((h n).take j)).continuous.1 (mapValid (T (h n)).continuous.2 hf.1)
  refine ⟨hNet i f hf.1, hNet (i+1) f hf.1, ?_⟩
  refine (orbit_direct_net hR hCore (hSuffix i) (hNet i f hf.1)).congr (fun n => ?_)
  let u := freeFlight (waitTime (h n) i) (suffixLabel T h i n f)
  let v := suffixLabel T h (i+1) n f
  have hu : Amplitude u := freeFlight_valid _ (hSuffix i n)
  have hv : Amplitude v := hSuffix (i+1) n
  calc
    _ = normAmp (v - u) := normCongr ((hDir n f hf.1).sub EventuallyEq.rfl)
    _ = dist (ampLp v) (ampLp u) := (amplitude_dist hv hu).symm
    _ = dist (ampLp u) (ampLp v) := dist_comm _ _
    _ = _ := amplitude_dist hu hv

end QG.Scalar.Dynamics.Einstein
