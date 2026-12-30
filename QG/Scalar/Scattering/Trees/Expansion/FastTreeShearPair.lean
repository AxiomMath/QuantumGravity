import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearRow
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWhitePlane
import QG.Scalar.Scattering.DatedPackets.DatedShearPolar
import QG.Scalar.Scattering.DatedPackets.DatedShearTensor
import QG.Scalar.Scattering.Products.SingleRange

/-! The ordered shear opening tested on a pair of single-particle packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private pairMomenta pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private datedShearTensor_integrable datedShearTensor_reflected
  from QG.Scalar.Scattering.DatedPackets.DatedShearTensor

/-- The ordered opening and the cut shear row have the same pairing on a product test. -/
theorem fastTreeShear_pair {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H} (hT : OrderedVertex S A T)
    (hF : x.F = S.fock c.hbar) {f g u : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hu : Amplitude u) :
    ⟪orderedPure (p.single f) (p.single g), orderedOpening S T (p.single u)⟫_ℂ =
      sectorInner (productLabel ![f, g]) (fastTreeShearRow c A.cut (S.wave 1 (p.single u))) := by
  let F (s : Spins 3) := spinTriple (s 0) (s 1) (s 2)
    (fun k => datedShearTensor_reflected c A.cut k s)
    (rotateScalar f) (rotateScalar g) (realMate (rotateScalar u))
  let C : ℂ := 6 / (c.hbar : ℂ)
  let P (z : Space3 × Space3) := conj (C * ∑ s, F s z)
  have hInt (s : Spins 3) : Integrable (F s) := datedShearTensor_integrable A hf hg hu s
  have hAdj :
      conj ⟪p.single u, (orderedOpening S T).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ =
        ⟪orderedPure (p.single f) (p.single g), orderedOpening S T (p.single u)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  have hOpen :
      ⟪orderedPure (p.single f) (p.single g), orderedOpening S T (p.single u)⟫_ℂ = ∫ z, P z := by
    rw [← hAdj, datedShear_polar p hT hF hf hg hu]
    change conj (C * ∑ s, ∫ z, F s z) = _
    rw [← integral_finsetSum _ (fun s _ => hInt s), ← integral_const_mul, ← integral_conj]
  let R (k : Shell 2) := ∑ b : Spins 2,
    conj (productLabel ![f, g] k b) * fastTreeShearRow c A.cut (S.wave 1 (p.single u)) k b
  have hWave : S.wave 1 (p.single u) =ᵐ[volume] oneBody u := by
    change (S.fock c.hbar).wave 1 (p.single u) =ᵐ[volume] _
    rw [← hF]
    exact single_wave p hu
  have hAdd : Measure.QuasiMeasurePreserving (fun z : Space3 × Space3 => z.1 + z.2)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_add volume volume
  have hOne := (volume_preserving_funUnique (Fin 1) Space3).symm
    (MeasurableEquiv.funUnique (Fin 1) Space3)
  have hNe := Measure.ae_ne (volume : Measure Space3) 0
  rw [hOpen]
  change (∫ z, P z) = ∫ k, R k
  rw [← (pairMomenta_preserving.symm pairMomenta).integral_comp' R]
  apply integral_congr_ae
  filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hNe,
    (plane_leg_quasiMeasurePreserving 1).ae hNe, hAdd.ae hNe,
    (plane_leg_quasiMeasurePreserving 0).ae hf.2,
    (plane_leg_quasiMeasurePreserving 1).ae hg.2, hAdd.ae hu.2,
    (hOne.quasiMeasurePreserving.comp hAdd).ae hWave] with z h₀ h₁ h₂ hsf hsg hsu hParent
  change S.wave 1 (p.single u) (fun _ => z.1 + z.2) = oneBody u (fun _ => z.1 + z.2) at hParent
  have hPlane := fastTreeShear_plane c A.cut z h₀ h₁ h₂ f g u hsf hsg hsu
  change _ = P z at hPlane
  change P z = R (pairMomenta.symm z)
  simp only [R, productLabel, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    fastTreeShearRow]
  change P z = ∑ b : Spins 2, conj (f z.1 (b 0) * g z.2 (b 1)) *
    ((Real.sqrt 2 : ℂ) * ∑ d : Component,
      ((A.cut.weight (planeTriple z) : ℂ) * fastTreeShear c (b 0) (b 1) d z) *
        S.wave 1 (p.single u) (fun _ => z.1 + z.2) (fun _ => d))
  rw [hParent, ← Equiv.sum_comp (finTwoArrowEquiv Component).symm, Fintype.sum_prod_type, ← hPlane]
  simp only [oneBody, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  change (Real.sqrt 2 : ℂ) * (A.cut.weight (planeTriple z) : ℂ) *
    (fastTreeShear c a b d z * conj (f z.1 a) * conj (g z.2 b) * u (z.1 + z.2) d) =
    (conj (f z.1 a) * conj (g z.2 b)) * ((Real.sqrt 2 : ℂ) *
      (((A.cut.weight (planeTriple z) : ℂ) * fastTreeShear c a b d z) * u (z.1 + z.2) d))
  ring

end QG.Scalar.Scattering
