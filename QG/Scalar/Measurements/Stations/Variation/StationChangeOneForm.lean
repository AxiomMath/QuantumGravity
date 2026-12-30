import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
import QG.Scalar.Fields.Reconstruction.CausalNormal

/-! The mixed odd read is a one-form on the signed punctured chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint ModeIndex Seed Completion Param Harmonics oddCurl polarFrame)
open QG.Scalar.Laboratory
open QG.Canonical.Null (tangentMix)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private metricPair_scale_left from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private metricPair_add_left from QG.Scalar.Fields.Reconstruction.CausalNormal
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false

theorem stationChange_oneForm {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (H : Harmonics) (m : ModeIndex) (a : QuotientPoint), a ∈ D.patch →
      ∀ v : QuotientPoint, let k := stationProbeMixed D H m (A-R).1
        k v a = v.1 * k (1,0) a + v.2 * k (0,1) a := by
  intro D J R A hR hA H m a ha v k
  let h := (A-R).1
  let T (w : QuotientPoint) (n : Angle) :=
    ∑ i, tangentMix D h a n.val w i * oddCurl (H.atMode m) n.val i
  have hp : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hi (w : QuotientPoint) : Integrable (T w) solid := by
    apply integrable_finsetSum
    intro i _
    refine flatFace_integrableSphere_of_continuousAt
      (f := fun n => tangentMix D h a n w i * oddCurl (H.atMode m) n i) ?_
    intro n
    have hs := (P.oddEnergy_smoothRows hχ hz hR hA (a,n.val) hp 1).1 w i
    exact (hs.continuousAt.comp (f := fun y => (a,y))
      (continuous_const.prodMk continuous_id).continuousAt).mul
      (seedOddCurl_contDiffAt H m i n.val).continuousAt
  have hFrame (n : Space3) :
      polarFrame D.q a n v 0 =
        v.1 • polarFrame D.q a n (1,0) 0 + v.2 • polarFrame D.q a n (0,1) 0 := by
    have hv : v = v.1 • ((1,0) : QuotientPoint) + v.2 • ((0,1) : QuotientPoint) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [polarFrame, inner_zero_right, zero_smul, sub_zero, smul_zero,
      Prod.mk_zero_zero, add_zero, map_add, map_smul]
  have hSplit (n : Angle) : T v n = v.1 * T (1,0) n + v.2 * T (0,1) n := by
    simp only [T, tangentMix, hFrame, metricPair_add_left, metricPair_scale_left,
      add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  change (∫ n, T v n ∂solid) / _ =
    v.1 * ((∫ n, T (1,0) n ∂solid) / _) + v.2 * ((∫ n, T (0,1) n ∂solid) / _)
  rw [integral_congr_ae (.of_forall hSplit),
    integral_add ((hi (1,0)).const_mul v.1) ((hi (0,1)).const_mul v.2),
    integral_const_mul,integral_const_mul,add_div,mul_div_assoc,mul_div_assoc]

end QG.Scalar.Measurements.Stations
