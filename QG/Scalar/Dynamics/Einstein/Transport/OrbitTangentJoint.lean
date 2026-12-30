import QG.Scalar.Dynamics.Einstein.Transport.OrbitTangentGradient
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTangentAmplitude
import QG.Scalar.Geometry.Flow.EinsteinTransport

/-! A compact set of incoming states gives one compact range of physical
tangent amplitudes, uniformly continuous in the base at all signed dates.
Order two is used for the topology. Order six fixes the allowed time. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (AmpCore coordinates_norm_le_xNorm)
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

variable {c : Constants}

def OrbitTangentControl (F : Geometry.EinsteinFlow c) (d : ℝ) : Prop :=
  ∀ {δ : ℝ} {A : Set Amp} {M : ℕ → ℝ}, δ ∈ Ioc 0 d →
    (∀ y ∈ A, SmoothEnergy y ∧ xNorm 6 y ≤ δ) →
    (∀ y ∈ A, ∀ m, xNorm m y ≤ M m) → IsCompact (coordinates 2 '' A) →
    ∀ {v : Amp}, AmpCore c v →
    let T := F.time / δ
    let a := fun p : Amp × ℝ => ampLp (toAmp c (F.tangent p.1 v p.2))
    (∃ K, ∀ y ∈ A, F.TangentInterval K y T) ∧
    IsCompact (a '' (A ×ˢ Icc (-T) T)) ∧
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ y ∈ A, ∀ z ∈ A,
      xNorm 2 (y - z) < η → ∀ t, |t| ≤ T → dist (a (y,t)) (a (z,t)) < ε

theorem orbit_tangent_control (F : Geometry.EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ OrbitTangentControl F d := by
  obtain ⟨d,hd,hdF,K,_,hGrad⟩ := orbit_tangent_gradient F
  refine ⟨d,hd,hdF,?_⟩
  intro δ A M hδ hA hM hComp v hv T a
  let metric : PseudoMetricSpace Amp := PseudoMetricSpace.induced (coordinates 2) inferInstance
  let : UniformSpace Amp := metric.toUniformSpace
  let : TopologicalSpace Amp := metric.toUniformSpace.toTopologicalSpace
  have hc : Topology.IsInducing (coordinates 2) := ⟨rfl⟩
  have hK : IsCompact A := hc.isCompact_iff.mpr hComp
  obtain ⟨hI,hG⟩ := hGrad (x := id) hδ hA hM hc.continuous.continuousOn hv.1
  have hT : 0 ≤ T := (div_pos F.sizes.2.1 hδ.1).le
  let g (y : Amp) (t : ℝ) := F.gradient.linearization (F.flow y t) (F.tangent y v t)
  have hCont : ContinuousOn a (A ×ˢ Icc (-T) T) := by
    refine orbit_tangent_amplitude c hK hT (v := v) (f := fun y => F.tangent y v)
      (g := g) (fun y hy => (hI y hy).initial v hv.1) ?_ ?_ ?_ hG
    · intro y hy t ht
      have h := ((hI y hy).physical hv).1 t (abs_le.mpr ht)
      exact ⟨h.1.1 0,h.1.2⟩
    · intro y hy t ht
      have hs := (hI y hy).solved.2 t ht
      exact F.gradient.linearization_smoothEnergy ⟨hs.1.1,hs.1.2.trans_le F.subset⟩ hs.2.1
        ((hI y hy).equation v hv.1 t (abs_le.mpr ht)).1 2
    · exact fun y hy t ht => ((hI y hy).equation v hv.1 t (abs_le.mpr ht)).2 0
  have hSet := hK.prod (isCompact_Icc (a := -T) (b := T))
  refine ⟨⟨K,hI⟩,hSet.image_of_continuousOn hCont,?_⟩
  intro ε hε
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hSet.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨η,hη,?_⟩
  intro y hy z hz hDiff t ht
  apply hUniform (y,t) ⟨hy,abs_le.mp ht⟩ (z,t) ⟨hz,abs_le.mp ht⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  change dist (coordinates 2 y) (coordinates 2 z) < η
  rw [dist_eq_norm,← coordinates_sub ((hA y hy).1 2) ((hA z hz).1 2)]
  exact (coordinates_norm_le_xNorm (x_sub ((hA y hy).1 2) ((hA z hz).1 2))).trans_lt hDiff

end QG.Scalar.Dynamics.Einstein
