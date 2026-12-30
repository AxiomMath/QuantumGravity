import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCarrier
import QG.Scalar.Measurements.Stations.Variation.StationEquatorSource

/-! Auxiliary Green representatives for homogeneous probes on the signed slab. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Canonical.Null
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private wardCarrier_invTime_ne wardCarrier_scalarDerivative
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCarrier

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z}

/-- The homogeneous Ward probe is a signed Green difference. The auxiliary
Euler source has the full slab in its locus. Its only role is to put the
probe in the domain of the signed Bondi move and current identities. -/
theorem StationEquatorFamily.probeGreen (E : StationEquatorFamily D) (w : Label) :
    ∃ S R A, Green c D.g D.field D.slab S R true ∧
      Green c D.g D.field D.slab S A false ∧ A - R = faceWardVariation D w := by
  let W := faceWardVariation D w
  obtain ⟨hW,hEq⟩ := E.ward w
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  obtain ⟨β,hSupp,hβ,_⟩ := hO.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,hBox⟩ := seedMaster_wardCarrier_box hβ (g := D.g)
    (fun p hp => wardCarrier_invTime_ne p (show p ∈ O by rwa [← hSupp]))
  let ψ (p : Four) := β p * Real.exp (a * p.1)
  let B : Source := (0,ψ)
  let S : Source := ((covariantEulerVariation c D.g D.field B).1,box D.g ψ)
  have hψ : ContDiff ℝ ∞ ψ := hβ.mul (by
    show ContDiff ℝ ∞ (fun p : Four => Real.exp (a * p.1))
    fun_prop)
  have hLocus : O ⊆ locus S := by
    rw [← hSupp]
    exact (subset_tsupport β).trans (hBox.trans subset_union_right)
  have hReg (n : ℕ) : ContDiffOn ℝ n B.1 O ∧ ContDiffOn ℝ n B.2 O :=
    ⟨contDiffOn_const, (hψ.of_le (by simp)).contDiffOn⟩
  have hg (p : Four) (hp : p ∈ O) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => D.g q i j) p :=
    ((wardBackground_smooth D i j).contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hφ (p : Four) (hp : p ∈ O) : ContDiffAt ℝ 2 D.field p :=
    ((station_scalar_smooth D).contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hdet (p : Four) (hp : p ∈ O) : IsUnit (D.g p).det :=
    isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
  have hm (p : Four) (hp : p ∈ O) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => B.1 q i j) p :=
    contDiffAt_metric_iff.mp ((hReg 2).1.contDiffAt (hO.mem_nhds hp)) i j
  have hB (p : Four) (hp : p ∈ O) :
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • B.1) (D.field + s • B.2) p)
        (S.1 p,S.2 p) 0 := by
    have h := hasDerivAt_fieldEq_at_solution (hg p hp) (hm p hp) (hφ p hp)
      ((hReg 2).2.contDiffAt (hO.mem_nhds hp)) (hdet p hp) (original_symm (D := D) p hp)
      (facePast_originalFieldEq (D := D) hp)
    have hs := h.snd
    change HasDerivAt (fun s : ℝ => box (D.g + s • (0 : Metric4)) (D.field + s • ψ) p)
      (scalarWaveVariation D.g B.1 D.field B.2 p) 0 at hs
    simp only [smul_zero, add_zero] at hs
    have hM := congrArg Prod.fst h.deriv.symm
    have hS := hs.unique (wardCarrier_scalarDerivative hψ hp)
    exact h.congr_deriv (Prod.ext hM hS)
  refine ⟨S,B,B+W,⟨hReg,fun p hp =>
    ⟨Matrix.isSymm_zero,hB p hp,fun _ => ⟨p,hLocus hp,.refl⟩⟩⟩,
    ⟨fun n => ⟨(hReg n).1.add (hW n).1,(hReg n).2.add (hW n).2⟩,?_⟩,
    show B + W - B = W by abel⟩
  intro p hp
  have hNear := hO.mem_nhds (show p ∈ O from hp)
  have hEuler := seedMaster_hasDerivAt_fieldEq_add (hg p hp) (hφ p hp) (hdet p hp)
    (original_symm (D := D) p hp) (facePast_originalFieldEq (D := D) hp)
    (hm p hp) ((hReg 2).2.contDiffAt hNear)
    (fun i j => contDiffAt_metric_iff.mp ((hW 2).1.contDiffAt hNear) i j)
    ((hW 2).2.contDiffAt hNear) (hB p hp) (hEq p hp).2
  exact ⟨Matrix.isSymm_zero.add (hEq p hp).1,by simpa only [add_zero] using hEuler,
    fun _ => ⟨p,hLocus hp,.refl⟩⟩

end QG.Scalar.Measurements.Stations
