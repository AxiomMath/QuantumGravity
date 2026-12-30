import QG.Scalar.Scattering.PairComparison.PairComparisonWaves
import QG.Scalar.Scattering.Collision.Angular.PairHard
import QG.Scalar.Scattering.PairComparison.PairLoss
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection

/-! The book proposition on the independently registered pair continuum. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} (p : Packets x)
  {A : CollisionData} {strength : ℝ} {hs : 0 < strength}
  (s : ChargeSeed c A hs) (hA : A.ratio = ratio)

local notation "Y" => pairComparisonRealization p s.data hA
local notation "Q" => pairComparisonPackets p s.data hA

set_option maxHeartbeats 1000000 in
/-- Assemble the independently registered comparison using its field
construction and spectral conjugation limits. -/
theorem pairComparison_bookPair (hfit : FullFit x.Q.cutoff x.C x.Q.embed)
    {f : Factors Y} {w : Field Y} {z : Residues Q f w} (m : Ends z)
    (hlimits : ∀ out v, Tendsto (fun t => (Y).F.free (-t) ((Y).energyMap ((Y).F.free t v)))
      (times out) (𝓝 (collision Y (if out then -1 / 2 else 1 / 2) v)))
    (hboost : ∀ L v, collision Y (1 / 2) ((Y).F.boost L v) =
      (Y).F.boost L (collision Y (1 / 2) v))
    (hpole : PoleCorrelation w) (hfield : FieldWaves m) :
    BookPair c s.data := by
  have hgen : GeneratorLaw Q s.data false := pairComparisonRealization_generator p s.data hA
  have hdefl : DeflectionLaw Q s.data := deflectionLaw_auxiliary Q s.data hgen hA s.equation
  have hLoss : UniformPairLoss Q := pairComparison_uniformLoss p s.data hA
  exact ⟨Y, Q, f, w, z, m, pairComparisonRealization_fit p s.data hA hfit,
    pairComparisonRealization_identity p s.data hA, hgen,
    pairComparison_completeWaves p s.data hA f z.spectral hlimits hboost,
    hdefl, hpole, hfield, hLoss,
    fun _ _ h => pairComparison_hard p s hA h, local_pair_loss Q hLoss⟩

end QG.Scalar.Scattering
