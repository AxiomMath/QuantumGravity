import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Measurements.Stations.Variation.StationVaryInverse

/-! The physical generator of a change between two dated singleton frames. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (AmpCore EinsteinFlow TangentBound boundedReal_congr)
open Geometry.Dirichlet (amplitude_velocity)
open Geometry.DifferenceProof (mapValid)
open private initial_amplitude from QG.Scalar.Geometry.Flow.EinsteinTransport
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {F : EinsteinFlow c} {x y v : Amp} {t T U K : ℝ}

private theorem varyDirect (R : ℝ → Tangent) (I : F.TangentInterval K x T)
    (ht : |t| < T) (hR : ∀ᶠ s in 𝓝 t, ∀ w, AmpCore c w →
      (R s).direct (toAmp c w) =ᵐ[volume] toAmp c (F.tangent x w s))
    (hv : AmpCore c v) :
    HasDerivAt (fun s => ampLp ((R s).direct (toAmp c v)))
      (ampLp (toAmp c (vectorField (F.gradient.linearization (F.flow x t) (F.tangent x v t))))) t := by
  obtain ⟨ha,_,hd⟩ := F.gradient.tangent_amplitude F.subset I.solved
    (I.equation v hv.1) (initial_amplitude I hv)
  apply (hd t (abs_lt.mp ht)).congr_of_eventuallyEq
  filter_upwards [hR,isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with s hs hs'
  exact ampLp_congr (mapValid (R s).continuous.1 hv.2)
    (ha s (abs_lt.mpr hs').le) (hs v hv)

/-- The same amplitude at the comparison date can be obtained by a
smooth reverse solution. Its forward derivative therefore uses precisely
the current energy representative of the other flight. -/
private theorem varyRestart (S : ℝ → Tangent) (I : F.TangentInterval K y T)
    (J : F.TangentInterval K (F.flow y t) U) (ht : |t| < T) (hu : 2*|t| ≤ U)
    (hback : F.flow (F.flow y t) (-t) =ᵐ[volume] y)
    (hS : ∀ᶠ s in 𝓝 t, ∀ w, AmpCore c w →
      (S s).direct (toAmp c w) =ᵐ[volume] toAmp c (F.tangent y w s))
    {a : Amp} (ha : Amplitude a) (hv : AmpCore c v) (he : a =ᵐ[volume] toAmp c v) :
    HasDerivAt (fun s => ampLp ((S s).direct ((S t).inverse a)))
      (ampLp (toAmp c (vectorField (F.gradient.linearization (F.flow y t) v)))) t := by
  let w := F.tangent (F.flow y t) v (-t)
  have hw : AmpCore c w := ((J.physical hv).1 (-t) (by rw [abs_neg]; linarith [abs_nonneg t])).1
  have heq : F.tangent y w t =ᵐ[volume] v := by
    simpa only [neg_neg] using J.inverse I (t := -t) (by rwa [abs_neg]) (by rw [abs_neg]; exact ht.le)
      hback hv.1
  have hImage : (S t).direct (toAmp c w) =ᵐ[volume] a := by
    refine (hS.self_of_nhds w hw).trans (EventuallyEq.trans ?_ he.symm)
    filter_upwards [heq] with p hp
    simp only [toAmp,weightedAmp,hp]
  have hInv : (S t).inverse a =ᵐ[volume] toAmp c w :=
    (boundedReal_congr (S t).continuous.2 ha (mapValid (S t).continuous.1 hw.2) hImage.symm).trans
      ((S t).onto _ hw.2).2
  have hd := varyDirect S I ht hS hw
  have hLin : F.gradient.linearization (F.flow y t) (F.tangent y w t) =
      F.gradient.linearization (F.flow y t) v := by
    simp only [Geometry.Dirichlet.PhaseGradient.linearization,tangent_coordinates_congr 2 heq]
  rw [hLin] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => ampLp_congr
    (mapValid (S s).continuous.1 (mapValid (S t).continuous.2 ha)) (mapValid (S s).continuous.1 hw.2)
    (boundedReal_congr (S s).continuous.1 (mapValid (S t).continuous.2 ha) hw.2 hInv)

/-- The two Hessians act on one propagated variation. The inverse
tangent is applied only after taking the difference of the velocities. -/
theorem stationVary_relative {B T' : ℝ} (R S : ℝ → Tangent)
    (hB : ∀ᶠ s in 𝓝 t, TangentBound B (S s))
    (hc : ∀ a, Amplitude a → ContinuousAt (fun s => ampLp ((S s).inverse a)) t)
    (I : F.TangentInterval K x T) (ht : |t| < T)
    (hR : ∀ᶠ s in 𝓝 t, ∀ w, AmpCore c w →
      (R s).direct (toAmp c w) =ᵐ[volume] toAmp c (F.tangent x w s))
    (I' : F.TangentInterval K y T') (J : F.TangentInterval K (F.flow y t) U)
    (ht' : |t| < T') (hu : 2*|t| ≤ U)
    (hback : F.flow (F.flow y t) (-t) =ᵐ[volume] y)
    (hS : ∀ᶠ s in 𝓝 t, ∀ w, AmpCore c w →
      (S s).direct (toAmp c w) =ᵐ[volume] toAmp c (F.tangent y w s))
    (hv : AmpCore c v) :
    let w := F.tangent x v t
    let g := F.gradient.linearization (F.flow x t) w - F.gradient.linearization (F.flow y t) w
    HasDerivAt (fun s => ampLp ((S s).inverse ((R s).direct (toAmp c v))))
      (ampLp ((S t).inverse (toAmp c (vectorField g)))) t := by
  intro w g
  have hw : AmpCore c w := ((I.physical hv).1 t ht.le).1
  have ha (s : ℝ) := mapValid (R s).continuous.1 hv.2
  have h₁ := varyDirect R I ht hR hv
  have h₂ := varyRestart S I' J ht' hu hback hS (ha t) hw (hR.self_of_nhds v hv)
  have he : toAmp c (vectorField g) =
      toAmp c (vectorField (F.gradient.linearization (F.flow x t) w)) -
      toAmp c (vectorField (F.gradient.linearization (F.flow y t) w)) := by
    funext p i
    simp only [g,toAmp,weightedAmp,Pi.smul_apply,vectorField,Pi.sub_apply,mul_sub,smul_sub]
  rw [he]
  exact stationVary_inverseDeriv S hB hc _ ha
    (amplitude_velocity c (F.gradient.linearization_X _ _))
    (amplitude_velocity c (F.gradient.linearization_X _ _)) h₁ h₂

end QG.Scalar.Measurements.Stations
