import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedEntry

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ComplexConjugate Convolution
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

theorem FlightFrameSeparatedEntry.antilinear {i j : Component} {a d : Space3 → ℂ}
    {q : Factor} (h : FlightFrameSeparatedEntry i j a d q) :
    ∀ z : ℂ, ∀ u : amplitudeSpace,
      q.1 (z • u) = conj z • q.1 u ∧ q.2 (z • u) = conj z • q.2 u := by
  intro z u
  have hReflected : ∀ᵐ r ∂volume, frameRep (z • u).val (-r) = z • frameRep u.val (-r) :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
      (frameRep_smul z u.val)
  have hLeft : (fun r => conj (a (-r) * frameRep (z • u).val (-r) j)) =ᵐ[volume]
      conj z • (fun r => conj (a (-r) * frameRep u.val (-r) j)) := by
    filter_upwards [hReflected] with r hr
    rw [hr]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ac_rfl
  have hRight : (fun r => conj (frameRep (z • u).val (-r) i)) =ᵐ[volume]
      conj z • (fun r => conj (frameRep u.val (-r) i)) := by
    filter_upwards [hReflected] with r hr
    rw [hr]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  have hSpectrum {f g : Space3 → ℂ} (he : f =ᵐ[volume] conj z • g) :
      radialAngularProductSpectrum d f = conj z • radialAngularProductSpectrum d g := by
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl he, convolution_smul,
      smul_comm (radialAngularFactor : ℂ)]
  have hProject (k : Space3) (l : Component) (w : ℂ) :
      radialMeshFibreProjection k (Pi.single l (conj z • w)) =
      conj z • radialMeshFibreProjection k (Pi.single l w) := by
    rw [Pi.single_smul']
    funext b
    simp only [radialMeshFibreProjection, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    change (q.1 (z • u)).val = conj z • (q.1 u).val
    apply frameRep_ext
    filter_upwards [h.1 (z • u), h.1 u, frameRep_smul (conj z) (q.1 u).val] with k hzu hu hout
    rw [hzu, hout]
    change _ = conj z • frameRep (q.1 u).val k
    rw [hu, hSpectrum hLeft]
    exact hProject k i _
  · apply Subtype.ext
    change (q.2 (z • u)).val = conj z • (q.2 u).val
    apply frameRep_ext
    filter_upwards [h.2 (z • u), h.2 u, frameRep_smul (conj z) (q.2 u).val] with k hzu hu hout
    rw [hzu, hout]
    change _ = conj z • frameRep (q.2 u).val k
    rw [hu, hSpectrum hRight, Pi.smul_apply, mul_smul_comm]
    exact hProject k j _

theorem flight_frame_separated_part {ι : Type*} (s : Finset ι)
    {i j : ι → Component} {a d : ι → Space3 → ℂ} {q : ι → Factor}
    (h : ∀ n ∈ s, FlightFrameSeparatedEntry (i n) (j n) (a n) (d n) (q n)) :
    flightFramePart (∑ n ∈ s, q n) =
      (1/2:ℝ) • (∑ n ∈ s, ((q n).1 + (q n).2)) := by
  let S : FrameOp := ∑ n ∈ s, ((q n).1 + (q n).2)
  have hsum : (∑ n ∈ s, q n).1 + (∑ n ∈ s, q n).2 = S := by
    rw [Prod.fst_sum, Prod.snd_sum]
    exact Finset.sum_add_distrib.symm
  apply ContinuousLinearMap.ext
  intro u
  have hI : S (Complex.I • u) = -Complex.I • S u := by
    simp only [S, sum_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨h₁, h₂⟩ := (h n hn).antilinear Complex.I u
    simp only [add_apply, h₁, h₂, Complex.conj_I, smul_add]
  change (1/4 : ℝ) • (((∑ n ∈ s, q n).1 + (∑ n ∈ s, q n).2) u +
    Complex.I • ((∑ n ∈ s, q n).1 + (∑ n ∈ s, q n).2) (Complex.I • u)) = (1/2 : ℝ) • S u
  rw [hsum, hI, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  module

end QG.Scalar.Fields
