import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianPairing
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The Hilbert adjoint of a zero-time Cartesian row reverses all active
slots and conjugates its density. -/

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable (c : Constants) {m n : ℕ} {R C : ℝ}
variable {K : Shell ((m+1)+1) × Shell ((n+1)+1) → ℂ}
variable (hR : 0 ≤ R) (hKc : Continuous K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- Conjugate transpose of the Cartesian coefficient, with each slot
keeping its own wave-vector coordinate. -/
def trialReverseKernel {X Y : Type*} (K : X × Y → ℂ) : Y × X → ℂ :=
  fun z => conj (K (z.2,z.1))

include hKc in
private theorem trialReverseKernel_continuous : Continuous (trialReverseKernel K) :=
  Complex.continuous_conj.comp (hKc.comp continuous_swap)

include hC in
private theorem trialReverseKernel_bound (z : Shell ((n+1)+1) × Shell ((m+1)+1)) :
    ‖trialReverseKernel K z‖ ≤ C := by
  simpa only [trialReverseKernel, Complex.norm_conj] using hC (z.2,z.1)

include hK in
private theorem trialReverseKernel_support {z : Shell ((n+1)+1) × Shell ((m+1)+1)}
    (hz : trialReverseKernel K z ≠ 0) : (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
  have h : K (z.2,z.1) ≠ 0 := by
    intro hh
    exact hz (by simp [trialReverseKernel, hh])
  exact (hK h).symm

local notation "T" => spatialTrialCartesianRow c hR hKc.measurable hC hK 0
local notation "U" => spatialTrialCartesianRow c hR (Continuous.measurable (trialReverseKernel_continuous hKc))
  (trialReverseKernel_bound hC) (fun h => trialReverseKernel_support hK h) 0

include hC hK in
private theorem trialCartesian_adjoint_test {u : Shell ((n+1)+1) → ℂ} {v : Shell ((m+1)+1) → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume) :
    ⟪hv₂.toLp, T hu₂.toLp⟫_ℂ = ⟪U hv₂.toLp, hu₂.toLp⟫_ℂ := by
  let μ := (volume : Measure (Shell (m+1)))
  let ν := (volume : Measure (Shell (n+1)))
  have : SFinite μ := inferInstanceAs (SFinite (volume : Measure (Fin (m+1) → Space3)))
  have : SFinite ν := inferInstanceAs (SFinite (volume : Measure (Fin (n+1) → Space3)))
  let e : Space3 × (Shell (m+1) × Shell (n+1)) ≃ᵐ Space3 × (Shell (n+1) × Shell (m+1)) :=
    (MeasurableEquiv.refl Space3).prodCongr MeasurableEquiv.prodComm
  have he : MeasurePreserving e ((volume : Measure Space3).prod (μ.prod ν))
      ((volume : Measure Space3).prod (ν.prod μ)) :=
    (MeasurePreserving.id _).prod measurePreserving_swap
  rw [← inner_conj_symm (U hv₂.toLp) hu₂.toLp,
    spatialTrialCartesianRow_pairing c hR hKc hC hK hu hv hu₂ hv₂,
    spatialTrialCartesianRow_pairing c hR (trialReverseKernel_continuous hKc)
      (trialReverseKernel_bound hC) (fun h => trialReverseKernel_support hK h) hv hu hv₂ hu₂,
    ← integral_conj]
  let G (y : Space3 × (Shell (n+1) × Shell (m+1))) : ℂ :=
    conj (conj (u (trialWaveVectorChart (n+1) (y.1,y.2.1))) *
      trialReverseKernel K (trialWaveVectorChart (n+1) (y.1,y.2.1),
        trialWaveVectorChart (m+1) (y.1,y.2.2)) *
      v (trialWaveVectorChart (m+1) (y.1,y.2.2)))
  change (∫ z : Space3 × (Shell (m+1) × Shell (n+1)),
    conj (v (trialWaveVectorChart (m+1) (z.1,z.2.1))) *
      K (trialWaveVectorChart (m+1) (z.1,z.2.1),trialWaveVectorChart (n+1) (z.1,z.2.2)) *
      u (trialWaveVectorChart (n+1) (z.1,z.2.2)) ∂(volume : Measure Space3).prod (μ.prod ν)) =
    ∫ y, G y ∂(volume : Measure Space3).prod (ν.prod μ)
  rw [← he.integral_comp e.measurableEmbedding G]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    let a := trialWaveVectorChart (m+1) (z.1,z.2.1)
    let b := trialWaveVectorChart (n+1) (z.1,z.2.2)
    change conj (v a) * K (a,b) * u b = conj (conj (u b) * conj (K (a,b)) * v a)
    simp only [map_mul, Complex.conj_conj]
    ring

/-- The conjugate-transposed density gives the genuine Hilbert adjoint
for every vector in the two Cartesian Hilbert spaces. -/
theorem spatialTrialCartesianRow_adjoint :
    (T).adjoint = U := by
  let fin := (volume : Measure (Shell ((n+1)+1)))
  let fout := (volume : Measure (Shell ((m+1)+1)))
  have : IsLocallyFiniteMeasure fin :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure (Fin ((n+1)+1) → Space3)))
  have : IsLocallyFiniteMeasure fout :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure (Fin ((m+1)+1) → Space3)))
  have : fin.WeaklyRegular := WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite fin
  have : fout.WeaklyRegular := WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite fout
  let Di := (Lp.boundedContinuousFunction ℂ 2 fin : Set (Lp ℂ 2 fin))
  let Do := (Lp.boundedContinuousFunction ℂ 2 fout : Set (Lp ℂ 2 fout))
  have hDi : Dense Di := Lp.boundedContinuousFunction_dense ℂ fin (by norm_num)
  have hDo : Dense Do := Lp.boundedContinuousFunction_dense ℂ fout (by norm_num)
  have hEq : ∀ v : Lp ℂ 2 fout, ∀ u : Lp ℂ 2 fin, ⟪v,T u⟫_ℂ = ⟪U v,u⟫_ℂ := by
    have hv (v : Lp ℂ 2 fout) (hvd : v ∈ Do) :
        (fun u : Lp ℂ 2 fin => ⟪v,T u⟫_ℂ) = (fun u => ⟪U v,u⟫_ℂ) := by
      apply Continuous.ext_on hDi (by fun_prop) (by fun_prop)
      intro u hud
      obtain ⟨f, hf⟩ := Lp.mem_boundedContinuousFunction_iff.mp hud
      obtain ⟨g, hg⟩ := Lp.mem_boundedContinuousFunction_iff.mp hvd
      have hfu : (u : _ → ℂ) =ᵐ[fin] f.toContinuousMap := by
        simpa only [hf] using f.toContinuousMap.coeFn_toAEEqFun fin
      have hgv : (v : _ → ℂ) =ᵐ[fout] g.toContinuousMap := by
        simpa only [hg] using g.toContinuousMap.coeFn_toAEEqFun fout
      have hf₂ := (Lp.memLp u).ae_eq hfu
      have hg₂ := (Lp.memLp v).ae_eq hgv
      have hu : hf₂.toLp f.toContinuousMap = u := Lp.ext (hf₂.coeFn_toLp.trans hfu.symm)
      have hv : hg₂.toLp g.toContinuousMap = v := Lp.ext (hg₂.coeFn_toLp.trans hgv.symm)
      change ⟪v,T u⟫_ℂ = ⟪U v,u⟫_ℂ
      rw [← hu, ← hv]
      exact trialCartesian_adjoint_test c hR hKc hC hK f.toContinuousMap.continuous g.toContinuousMap.continuous hf₂ hg₂
    intro v u
    exact congrFun (Continuous.ext_on hDo
      (show Continuous (fun v : Lp ℂ 2 fout => ⟪v,T u⟫_ℂ) by fun_prop)
      (show Continuous (fun v : Lp ℂ 2 fout => ⟪U v,u⟫_ℂ) by fun_prop)
      (fun v hvd => congrFun (hv v hvd) u)) v
  ext v : 1
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hEq v u

end QG.Scalar.Scattering
