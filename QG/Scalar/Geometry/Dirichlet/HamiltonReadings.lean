import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Dirichlet.SymplecticPair
import QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-! The exact label Hamilton equation for the stationary Einstein flow. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

private theorem pair_toAmp_right (c : Constants) (y v : Amp) :
    pairAmp y (toAmp c v) = pairAmp (toAmp c y) v := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl (fun i _ => ?_)
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem label_hamiltonian_velocity (g : Amp) (v : Label) :
    ell units (amplitude units.hbar v) (vectorField g) = 2 * (pairAmp g (energyData units v)).re := by
  change 2 * (pairAmp (vectorField g) (toAmp units (amplitude units.hbar v))).im = _
  rw [pair_toAmp_right, ← Boson.realFrame_pair_congr EventuallyEq.rfl (Fields.energy_toAmp_ae units v),
    toAmp_vectorField_pair_im]
  simp only [show units.hbar = 1 from rfl, inv_one, one_mul]

/-- The actual stationary action and each label reading have the same derivative
at every interior date of a solved interval. -/
theorem StrongBranch.hamilton_of_solves (B : StrongBranch units) {T t : ℝ} {x : Amp} {f : ℝ → Amp}
    (hf : solves B.radius B.gradient.grad x f T) (ht : t ∈ Ioo (-T) T) :
    hamilton f (fun _ => B.base.lift) t := by
  intro v
  let w := energyData units v
  let g := B.gradient.grad (f t)
  have hw := CarrierLabels.smoothLabels units v
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hb, hs, _⟩ := hf.2 t ht'
  refine ⟨2 * (pairAmp g w).re, ?_, ?_⟩
  · apply ((B.slope (f t) hb w (hw 2)).1).congr_of_eventuallyEq
    filter_upwards [energy_ray_ball hb (hw 2)] with u hu
    exact (B.constrained (f t + u • w) hu (fun m => x_add (hs m) (x_smul u (hw m)))).2.2.1.symm
  · have hD := (Fields.ellPhase units v).hasFDerivAt.comp_hasDerivAt t
      (solves_coordinates_hasDerivAt hf 0 t ht')
    change HasDerivAt (fun s => Fields.ellPhase units v (coordinates 0 (f s)))
      (Fields.ellPhase units v (coordinates 0 (vectorField g))) t at hD
    rw [Fields.ellPhase_coordinates units v (vectorField_X0 (B.analytic (f t) hb).1),
      label_hamiltonian_velocity] at hD
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hst
    exact (Fields.ellPhase_coordinates units v ((hf.2 s (Ioo_subset_Icc_self hst)).2.1 0)).symm

/-- The buffered solved interval proves the exact Hamilton equation through
both public time endpoints, for every label at the prescribed units. -/
theorem EinsteinFlow.hamilton (F : EinsteinFlow units) {x : Amp} {δ t : ℝ}
    (hx : SmoothEnergy x) (hd : xNorm 6 x ≤ δ) (hδ : δ ∈ Ioc 0 F.size) (ht : |t| ≤ F.time / δ) :
    Canonical.BH.RegularFlow.hamilton (F.flow x) (fun _ => F.base.lift) t := by
  exact F.toHamiltonianBranch.toStrongBranch.hamilton_of_solves
    (F.solved x hx δ hd (F.public_size hδ)).1 (abs_lt.mp (ht.trans_lt (F.public_time hδ.1)))

end QG.Scalar.Geometry
