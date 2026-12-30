import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-! Superposition of the compact annular solutions on the graph. -/

noncomputable section

open Filter Set
open QG.ScalarModel.Null (QuotientPoint)
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical mixed master equation with connection and potential. -/
def seedMasterSystem (d : QuotientPoint → ℝ) (A Z : QuotientPoint → E →L[ℝ] E)
    (T : QuotientPoint → E) (p : QuotientPoint) : Prop :=
  (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv T) p + A p (radialSliceDeriv T p)) =
    radialSliceDeriv (fun q => d q • radialSliceDeriv T q) p + Z p (T p)

private theorem annularSum_radial {n : ℕ} {T : Fin n → QuotientPoint → E}
    {p : QuotientPoint} (hT : ∀ i, DifferentiableAt ℝ (T i) p) :
    radialSliceDeriv (fun q => ∑ i, T i q) p = ∑ i, radialSliceDeriv (T i) p := by
  unfold radialSliceDeriv
  exact deriv_fun_sum fun i _ => (hT i).comp p.2
    (differentiableAt_const (c := p.1) |>.prodMk differentiableAt_id)

private theorem annularSum_angular {n : ℕ} {T : Fin n → QuotientPoint → E}
    {p : QuotientPoint} (hT : ∀ i, DifferentiableAt ℝ (T i) p) :
    angularSliceDeriv (fun q => ∑ i, T i q) p = ∑ i, angularSliceDeriv (T i) p := by
  unfold angularSliceDeriv
  exact deriv_fun_sum fun i _ => (hT i).comp p.1
    (differentiableAt_id.prodMk (differentiableAt_const (c := p.2)))

private theorem annularSum_system {n : ℕ} {T : Fin n → QuotientPoint → E}
    {d : QuotientPoint → ℝ} {A Z : QuotientPoint → E →L[ℝ] E} {p : QuotientPoint}
    (hd : DifferentiableAt ℝ d p) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hSystem : ∀ i, seedMasterSystem d A Z (T i) p) :
    seedMasterSystem d A Z (fun q => ∑ i, T i q) p := by
  let W (q : QuotientPoint) := ∑ i, T i q
  have hTd (i : Fin n) (q : QuotientPoint) : DifferentiableAt ℝ (T i) q :=
    (hT i).differentiable (by simp) q
  have hRad (q : QuotientPoint) : radialSliceDeriv W q = ∑ i, radialSliceDeriv (T i) q :=
    annularSum_radial (fun i => hTd i q)
  have hAng : angularSliceDeriv W = fun q => ∑ i, angularSliceDeriv (T i) q :=
    funext fun q => annularSum_angular (fun i => hTd i q)
  have hAngD (i : Fin n) : DifferentiableAt ℝ (angularSliceDeriv (T i)) p := by
    rw [show angularSliceDeriv (T i) = fun q => fderiv ℝ (T i) q (1,0) from
      funext fun q => angularSliceDeriv_eq (hTd i q)]
    have hJet : ContDiff ℝ ∞ (fderiv ℝ (T i)) := (hT i).fderiv_right (by simp)
    exact (hJet.clm_apply contDiff_const).differentiable (by simp) p
  have hFlux : (fun q => d q • radialSliceDeriv W q) =
      fun q => ∑ i, d q • radialSliceDeriv (T i) q := by
    funext q
    rw [hRad,Finset.smul_sum]
  have hFluxD (i : Fin n) : DifferentiableAt ℝ (fun q => d q • radialSliceDeriv (T i) q) p :=
    hd.smul ((radialSliceDeriv_contDiffAt (m := 1) ((hT i).contDiffAt.of_le (by simp))).differentiableAt_one)
  change seedMasterSystem d A Z W p
  unfold seedMasterSystem at hSystem ⊢
  rw [hAng,annularSum_radial hAngD,hRad,hFlux,annularSum_radial hFluxD]
  simpa only [W,map_sum,smul_add,Finset.sum_add_distrib,Finset.smul_sum] using
    Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) (fun i _ => hSystem i)

/-- The compactly supported finite sum retains the physical equation near
every positive-radius graph point, the exact graph data, and the zero germs. -/
theorem seedMasterAnnularSum [CompleteSpace E] {S : Set QuotientPoint} (hS : IsOpen S)
    {d : QuotientPoint → ℝ} {A Z : QuotientPoint → E →L[ℝ] E} (hd : ContDiffOn ℝ ∞ d S)
    {γ : ℝ → QuotientPoint} {R : ℝ} (hγ : MapsTo γ (Ioo 0 R) S)
    {f : ℝ → E} {n : ℕ} (g : Fin n → ℝ → E) (T : Fin n → QuotientPoint → E)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgSupport : ∀ i, tsupport (g i) ⊆ tsupport f)
    (hf : ∀ r, f r = ∑ i, g i r)
    (hT : ∀ i, ContDiff ℝ ∞ (T i)) (hCompact : ∀ i, HasCompactSupport (T i))
    (hSupport : ∀ i, tsupport (T i) ⊆ S)
    (hSystem : ∀ i, ∀ r ∈ Ioo 0 R, ∀ᶠ p in 𝓝 (γ r), seedMasterSystem d A Z (T i) p)
    (hData : ∀ i r, T i (γ r) = g i r ∧ radialSliceDeriv (T i) (γ r) = deriv (g i) r ∧
      angularSliceDeriv (T i) (γ r) = 0 ∧ (g i =ᶠ[𝓝 r] 0 → T i =ᶠ[𝓝 (γ r)] 0)) :
    ∃ W : QuotientPoint → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ S ∧
      (∀ r ∈ Ioo 0 R, ∀ᶠ p in 𝓝 (γ r), seedMasterSystem d A Z W p) ∧
      ∀ r, W (γ r) = f r ∧ radialSliceDeriv W (γ r) = deriv f r ∧
        angularSliceDeriv W (γ r) = 0 ∧ (f =ᶠ[𝓝 r] 0 → W =ᶠ[𝓝 (γ r)] 0) := by
  let W (p : QuotientPoint) := ∑ i, T i p
  let K := ⋃ i, tsupport (T i)
  have hK : IsCompact K := isCompact_iUnion hCompact
  have hKS : K ⊆ S := iUnion_subset hSupport
  have hWK : tsupport W ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hOut
    exact hp (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport
      (fun hi => hOut (mem_iUnion.mpr ⟨i,hi⟩)))
  have hW : ContDiff ℝ ∞ W := ContDiff.sum fun i _ => hT i
  have hTd (i : Fin n) (p : QuotientPoint) : DifferentiableAt ℝ (T i) p :=
    (hT i).differentiable (by simp) p
  refine ⟨W,hW,hK.of_isClosed_subset (isClosed_tsupport _) hWK,hWK.trans hKS,?_,?_⟩
  · intro r hr
    filter_upwards [hS.mem_nhds (hγ hr),eventually_all.mpr fun i => hSystem i r hr] with p hp hSys
    exact annularSum_system ((hd.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)) hT hSys
  · intro r
    have hdf : deriv f r = ∑ i, deriv (g i) r := by
      rw [show f = fun t => ∑ i, g i t from funext hf]
      exact deriv_fun_sum fun i _ => (hg i).differentiable (by simp) r
    refine ⟨?_,?_,?_,fun hZero => ?_⟩
    · change (∑ i, T i (γ r)) = f r
      rw [hf r]
      exact Finset.sum_congr rfl fun i _ => (hData i r).1
    · rw [annularSum_radial (fun i => hTd i (γ r)),hdf]
      exact Finset.sum_congr rfl fun i _ => (hData i r).2.1
    · rw [annularSum_angular (fun i => hTd i (γ r))]
      exact Finset.sum_eq_zero fun i _ => (hData i r).2.2.1
    · have hr : r ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr hZero
      have hZeroT (i : Fin n) : T i =ᶠ[𝓝 (γ r)] 0 := (hData i r).2.2.2
        (notMem_tsupport_iff_eventuallyEq.mp fun hi => hr (hgSupport i hi))
      filter_upwards [eventually_all.mpr hZeroT] with p hp
      exact Finset.sum_eq_zero fun i _ => hp i

end QG.Scalar.Laboratory
