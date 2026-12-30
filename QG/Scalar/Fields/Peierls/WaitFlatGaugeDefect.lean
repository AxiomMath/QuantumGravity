import QG.Scalar.Fields.Peierls.WaitFlatGaugeLoad
import QG.Scalar.Fields.Slices.WaitGreenSolutions
import QG.Scalar.Fields.Peierls.WaitEulerParameterJets

/-! The negative weak gauge defect on the potential tests, realized as a
smooth dual load for compact spatial variations on the open signed wait. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- Negate the potential-test gauge error. The sign in the first row is
opposite to the momentum part of the canonical generator pairing. The
coefficient in the second row is twice the flat trace-free divergence. -/
def flatGaugeDefectCoefficient (m : ScalarModel.Four → Mat3) (trP : Function4) : AuxiliarySlot → Function4
  | (false,none) => trP
  | (false,some i) => fun p => 2 * ∑ j : Axis,
      d4 (fun q => traceFree (m q) i j) j.succ p
  | (true,_) => 0

private theorem flatGaugeDefectCoefficient_smooth {I : Set ℝ} (hI : IsOpen I)
    {m : ScalarModel.Four → Mat3} {trP : Function4}
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) (I ×ˢ univ))
    (hP : ContDiffOn ℝ ∞ trP (I ×ˢ univ)) (k : AuxiliarySlot) :
    ContDiffOn ℝ ∞ (flatGaugeDefectCoefficient m trP k) (I ×ˢ univ) := by
  rcases k with ⟨(_ | _), (_ | i)⟩
  · exact hP
  · apply contDiffOn_const.mul
    apply ContDiffOn.sum
    intro j _
    apply contDiffOn_d4_of_isOpen (hI.prod isOpen_univ)
    change ContDiffOn ℝ ∞ (fun p => m p i j - kr i j * (m p).trace / 3) (I ×ˢ univ)
    exact (hm i j).sub ((contDiffOn_const.mul (ContDiffOn.sum fun k _ => hm k k)).div_const 3)
  · exact contDiffOn_const
  · exact contDiffOn_const

/-- If the metric direction vanishes as a germ, the flat spatial
coordinate defect vanishes there regardless of the momentum trace. -/
theorem flatGaugeDefectCoefficient_zero_of_germs {m : ScalarModel.Four → Mat3} {trP : Function4}
    {p : ScalarModel.Four} (hm : m =ᶠ[𝓝 p] 0) (hP : trP p = 0) (k : AuxiliarySlot) :
    flatGaugeDefectCoefficient m trP k p = 0 := by
  rcases k with ⟨(_ | _), (_ | i)⟩
  · exact hP
  · apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro j _
    have h : (fun q => traceFree (m q) i j) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) :=
      hm.mono fun q hq => by simp [show m q = (0 : Mat3) from hq,traceFree]
    simp [d4,h.fderiv_eq]
  · rfl
  · rfl

/-- The exact defect load is smooth in time in the strong elliptic dual.
Only a uniform compact spatial carrier on a neighborhood of each date
is used. The conclusion retains its literal signed coefficient tests. -/
theorem exists_flatGaugeDefectLoad {I : Set ℝ} (hI : IsOpen I)
    {m : ScalarModel.Four → Mat3} {trP : Function4}
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) (I ×ˢ univ))
    (hP : ContDiffOn ℝ ∞ trP (I ×ˢ univ))
    (hc : ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ K : Set Space3, IsCompact K ∧
      ∀ s r, s ∈ U → r ∉ K → m =ᶠ[𝓝 (s,r)] 0 ∧ trP (s,r) = 0) :
    ∃ L : ℝ → Auxiliary 2 →L[ℝ] ℝ, ContDiffOn ℝ ∞ L I ∧
      ContDiffOn ℝ ∞ (fun p : ScalarModel.Four =>
        (L p.1).comp (auxShift (-p.2)).toContinuousLinearMap) (I ×ˢ univ) ∧
      ∀ t ∈ I, ∀ b : TestAux, L t (includeAux 2 b) =
        ∑ k : AuxiliarySlot, ∫ r, flatGaugeDefectCoefficient m trP k (t,r) *
          testSlot k (ellipticAux b) r := by
  classical
  let g := flatGaugeDefectCoefficient m trP
  have hg := flatGaugeDefectCoefficient_smooth hI hm hP
  have hK (t : ℝ) (ht : t ∈ I) : ∃ K : Set Space3, IsCompact K ∧
      ∀ k r, r ∉ K → g k (t,r) = 0 := by
    obtain ⟨U,hU,K,hK,hZ⟩ := hc t ht
    exact ⟨K,hK,fun k r hr => flatGaugeDefectCoefficient_zero_of_germs
      (hZ t r (mem_of_mem_nhds hU) hr).1 (hZ t r (mem_of_mem_nhds hU) hr).2 k⟩
  let a (t : ℝ) (k : AuxiliarySlot) : Test := if ht : t ∈ I then
    (HasCompactSupport.intro (hK t ht).choose_spec.1 ((hK t ht).choose_spec.2 k)).toSchwartzMap
      (contDiffOn_univ.mp ((hg k).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun r (_ : r ∈ (univ : Set Space3)) => ⟨ht,mem_univ _⟩))) else 0
  have ha (t : ℝ) (ht : t ∈ I) (k : AuxiliarySlot) (r : Space3) : a t k r = g k (t,r) := by
    simp only [a,dite_eq_left ht]
    rfl
  have hCompact : ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ K : Set Space3, IsCompact K ∧
      ∀ k s r, s ∈ U → r ∉ K → g k (s,r) = 0 := by
    intro t ht
    obtain ⟨U,hU,K,hK,hZ⟩ := hc t ht
    exact ⟨U,hU,K,hK,fun k s r hs hr => flatGaugeDefectCoefficient_zero_of_germs
      (hZ s r hs hr).1 (hZ s r hs hr).2 k⟩
  refine ⟨fun t => ellipticAuxiliaryCoefficientLoad (a t),
    contDiffOn_ellipticAuxiliaryCoefficientLoad_of_locally_compact hI hg hCompact ha,
    contDiffOn_ellipticAuxiliaryCoefficientLoad_orbit_of_locally_compact hI hg hCompact ha,?_⟩
  intro t ht b
  simp only [ellipticAuxiliaryCoefficientLoad_test,ha t ht,g]

end QG.Scalar.Fields
