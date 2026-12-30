import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinatesDomain
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

/-! Real-linear vacuum synthesis into the screened one-body carrier. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private flatCore_data flatCore_extend from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

set_option autoImplicit false

private def flatCoreSupport {B : ℝ} (F : stationFlatDomain B) : Finset ModeIndex :=
  (stationFlatDomain_mem_iff.mp F.property).2.toFinset

private theorem flatCoreSupport_covers {B : ℝ} (F : stationFlatDomain B) :
    Function.support F.val ⊆ ↑(flatCoreSupport F) := by
  intro j hj
  simpa only [Finset.mem_coe, flatCoreSupport, Finite.mem_toFinset] using hj

private def flatCoreValue (c : Constants) (I : Band) (ζ : ℂ) {B : ℝ}
    (F : stationFlatDomain B) : FaceOneBody :=
  ζ • faceOneBodyOfAmp (stationFlatSum c I (flatCoreSupport F) F.val)
    (stationFlatSum_amplitude c I (flatCoreSupport F) F.val)

private theorem flatCoreValue_eq (c : Constants) (I : Band) (ζ : ℂ) {B : ℝ}
    (F : stationFlatDomain B) {s : Finset ModeIndex} (hs : Function.support F.val ⊆ ↑s) :
    flatCoreValue c I ζ F = ζ • faceOneBodyOfAmp (stationFlatSum c I s F.val)
      (stationFlatSum_amplitude c I s F.val) := by
  have h := (flatCore_extend c I (flatCoreSupport_covers F)
    (Finset.subset_union_left : flatCoreSupport F ⊆ flatCoreSupport F ∪ s)).symm.trans
    (flatCore_extend c I hs Finset.subset_union_right)
  apply Subtype.ext
  change ζ • ampLp (stationFlatSum c I (flatCoreSupport F) F.val) =
    ζ • ampLp (stationFlatSum c I s F.val)
  rw [ampLp_congr (stationFlatSum_amplitude c I _ _) (stationFlatSum_amplitude c I _ _) h]

/-- The marked vacuum inverse on the real space of smooth finite-mode profiles,
followed by multiplication by `ζ` in the physical one-body space. -/
def stationFlatCoreMap (c : Constants) (I : Band) (B : ℝ) (ζ : ℂ) :
    stationFlatDomain B →ₗ[ℝ] FaceOneBody where
  toFun := flatCoreValue c I ζ
  map_add' F G := by
    let s := flatCoreSupport F ∪ flatCoreSupport G
    have hsF : Function.support F.val ⊆ ↑s :=
      fun _ hj => Finset.subset_union_left (flatCoreSupport_covers F hj)
    have hsG : Function.support G.val ⊆ ↑s :=
      fun _ hj => Finset.subset_union_right (flatCoreSupport_covers G hj)
    have hsFG : Function.support (F+G).val ⊆ ↑s :=
      (Function.support_add F.val G.val).trans (union_subset hsF hsG)
    rw [flatCoreValue_eq c I ζ (F+G) hsFG, flatCoreValue_eq c I ζ F hsF,
      flatCoreValue_eq c I ζ G hsG]
    have hF := (stationFlatDomain_mem_iff.mp F.property).1
    have hG := (stationFlatDomain_mem_iff.mp G.property).1
    have haF := stationFlatSum_amplitude c I s F.val
    have haG := stationFlatSum_amplitude c I s G.val
    have hEq : stationFlatSum c I s (F+G).val =ᵐ[volume]
        stationFlatSum c I s F.val + stationFlatSum c I s G.val := by
      simpa only [Submodule.coe_add, one_smul] using stationFlatSum_realLinear c I s 1
        (fun j _ => (flatCore_data hF j).1) (fun j _ => (flatCore_data hF j).2.1)
        (fun j _ => (flatCore_data hG j).1) (fun j _ => (flatCore_data hG j).2.1)
    apply Subtype.ext
    change ζ • ampLp (stationFlatSum c I s (F+G).val) =
      ζ • ampLp (stationFlatSum c I s F.val) + ζ • ampLp (stationFlatSum c I s G.val)
    rw [ampLp_congr (stationFlatSum_amplitude c I _ _) (amplitude_add haF haG) hEq,
      ampLp_add haF haG, smul_add]
  map_smul' a F := by
    let s := flatCoreSupport F
    have hF := (stationFlatDomain_mem_iff.mp F.property).1
    have hsF : Function.support F.val ⊆ ↑s := flatCoreSupport_covers F
    have hsAF : Function.support (a • F).val ⊆ ↑s :=
      (Function.support_const_smul_subset a F.val).trans hsF
    rw [flatCoreValue_eq c I ζ (a • F) hsAF, flatCoreValue_eq c I ζ F hsF]
    have haF := stationFlatSum_amplitude c I s F.val
    have hEq := stationFlatSum_smul c I s a (fun j _ => (flatCore_data hF j).1)
      (fun j _ => (flatCore_data hF j).2.1)
    rw [Geometry.DifferenceProof.real_smul_amp] at hEq
    apply Subtype.ext
    change ζ • ampLp (stationFlatSum c I s (a • F.val)) =
      (a : ℂ) • (ζ • ampLp (stationFlatSum c I s F.val))
    rw [ampLp_congr (stationFlatSum_amplitude c I _ _) (amplitude_smul _ haF) hEq,
      ampLp_smul _ haF, smul_comm ζ (a : ℂ)]

/-- Any finite cover of the angular support gives the same rotated one-body vector. -/
theorem stationFlatCoreMap_apply (c : Constants) (I : Band) (B : ℝ) (ζ : ℂ)
    (F : stationFlatDomain B) {s : Finset ModeIndex} (hs : Function.support F.val ⊆ ↑s) :
    stationFlatCoreMap c I B ζ F = ζ • faceOneBodyOfAmp (stationFlatSum c I s F.val)
      (stationFlatSum_amplitude c I s F.val) :=
  flatCoreValue_eq c I ζ F hs

end QG.Scalar.Measurements.Stations
