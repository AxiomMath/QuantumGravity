import QG.Scalar.Laboratory.Communication.Probes.ProbeTerm
import QG.Scalar.Laboratory.Communication.Probes.OrbitColumn
import QG.Scalar.Laboratory.Communication.Probes.WickVacuum
import QG.Scalar.Laboratory.Communication.Probes.OrdinaryOrbit

/-! Pull the vacuum and graph vectors through one displacement. The
quadratic vacuum vector q is fixed before varying the coherent input. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

def HasOrbit (X : ProbeTerm) (a : Shear c) (S : Sectors H) (b : WhiteBasis) (q : H.E) : Prop :=
  ∀ k : Amp, Amplitude k →
    ∃ y, Graph (X.spectrum a S b).operator (S.expVec k) y ∧
      OrbitColumn S k (X.direction k) (X.amount k) q y

theorem orbit (X : ProbeTerm) (a : Shear c) (S : Sectors H) (b : WhiteBasis) :
    ∃ q, X.HasOrbit a S b q := by
  cases X with
  | ordinary d hd =>
    have hA := (generators_spec a S b hd).2
    obtain ⟨u,hu,_⟩ := ordinary_vacuum_graph S hd hA
    refine ⟨0, fun k hk => ⟨_,expVec_graph S hk (ordinary_orbit S hd hA hu hk),
      hd,inner_zero_right _,?_,_,u,hA,hu,?_⟩⟩
    · intro _ _ _ _ v _
      exact inner_zero_right v
    · rw [zero_add]
      rfl
  | wick P =>
    obtain ⟨q,hq,hv,ho⟩ := wick_vacuum S b P
    refine ⟨q,?_⟩
    intro k hk
    have hd := P.quadraticVelocity_valid k
    have hA := (generators_spec a S b hd).2
    obtain ⟨u,hu,_⟩ := ordinary_vacuum_graph S hd hA
    have hD := P.quadratic_graph_displacement S b hk hA hq hu
    exact ⟨_, expVec_graph S hk hD, hd,hv,ho,_,u,hA,hu,rfl⟩

end QG.Scalar.Measurements.Laboratory.ProbeTerm
