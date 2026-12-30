import QG.Scalar.Measurements.Stations.Pulses.StationMomentFrame
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCoordinates
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
import QG.Scalar.Measurements.Stations.Readout.StationRowRestriction

/-! A common normalized chart for the actual and ideal station arrays. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationRows QG.Canonical.StationFlags
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem sharpChart_symplectic {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {f : AxisIndex α → Amp} {g : AxisIndex β → Amp}
    (hf : Shift (fun j => f (j,false)) (fun j => f (j,true)))
    (hg : Shift (fun j => g (j,false)) (fun j => g (j,true)))
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) :
    symplecticAdjoint A * A = 1 := by
  refine (stationSkew_coordinates hf hg A hA).2.trans ?_
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- One finite field chart represents both station arrays and their selected ideal columns. -/
theorem stationSharpChart {N : ℕ} {k : Scale N} (A : Layout k)
    (u a : AxisIndex k.Ports → Amp) (v b : AxisIndex A.Ports → Amp)
    (hu : Shift (fun i => u (i,false)) (fun i => u (i,true)))
    (hb : Shift (fun i => b (i,false)) (fun i => b (i,true)))
    (hv : ∀ j, Amplitude (v j))
    (hRow : ∀ g : Group k A.rows, Shift
      (fun i : ↥(A.group g) => v (i.val,false)) (fun i : ↥(A.group g) => v (i.val,true)))
    (hMix : ∀ i s, a (i,s) =ᵐ[volume] A.selected (fun j => b (j,s)) i)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (huM : stationSynthesisBound u M) (haM : stationSynthesisBound a M)
    (hvM : stationSynthesisBound v M) (hbM : stationSynthesisBound b M)
    (hErr : stationSynthesisBound (u-a) δ) (hErr' : stationSynthesisBound (v-b) δ) :
    ∃ (n : ℕ) (f : AxisIndex (Fin n) → Amp)
      (U H : Matrix (AxisIndex (Fin n)) (AxisIndex k.Ports) ℝ)
      (V G : Matrix (AxisIndex (Fin n)) (AxisIndex A.Ports) ℝ),
      Shift (fun j => f (j,false)) (fun j => f (j,true)) ∧
      (∀ j, f (j,true) = Complex.I • f (j,false)) ∧
      (∀ j, u j =ᵐ[volume] ∑ p, U p j • f p) ∧
      (∀ j, v j =ᵐ[volume] ∑ p, V p j • f p) ∧
      symplecticAdjoint U * U = 1 ∧ symplecticAdjoint H * H = 1 ∧
      symplecticAdjoint G * G = 1 ∧
      (∀ g, let D := stationRowRestrict V (fun j : ↥(A.group g) => j.val)
        symplecticAdjoint D * D = 1) ∧
      (∀ i s, A.selected (fun j => G.col (j,s)) i = H.col (i,s)) ∧
      ‖U‖ ≤ Real.sqrt 2*M ∧ ‖H‖ ≤ Real.sqrt 2*M ∧
      ‖V‖ ≤ Real.sqrt 2*M ∧ ‖G‖ ≤ Real.sqrt 2*M ∧
      ‖U-H‖ ≤ Real.sqrt 2*δ ∧ ‖V-G‖ ≤ Real.sqrt 2*δ := by
  let family : AxisIndex k.Ports ⊕ (Bool × AxisIndex A.Ports) → Amp :=
    Sum.elim u (fun p => if p.1 then b p.2 else v p.2)
  have hFamily : ∀ j, Amplitude (family j) := by
    rintro (j | ⟨s,j⟩)
    · exact stationAxis_valid hu j
    · cases s
      · exact hv j
      · exact stationAxis_valid hb j
  obtain ⟨n,f,C,hf,hI,hRep,_,hNorm⟩ := stationMomentFrame family hFamily
  let U : Matrix (AxisIndex (Fin n)) (AxisIndex k.Ports) ℝ :=
    fun p j => C p (.inl j)
  let V : Matrix (AxisIndex (Fin n)) (AxisIndex A.Ports) ℝ :=
    fun p j => C p (.inr (false,j))
  let G : Matrix (AxisIndex (Fin n)) (AxisIndex A.Ports) ℝ :=
    fun p j => C p (.inr (true,j))
  let H : Matrix (AxisIndex (Fin n)) (AxisIndex k.Ports) ℝ :=
    fun p j => A.selected (fun i => G.col (i,j.2)) j.1 p
  have hU (j : AxisIndex k.Ports) : u j =ᵐ[volume] ∑ p, U p j • f p := hRep (.inl j)
  have hV (j : AxisIndex A.Ports) : v j =ᵐ[volume] ∑ p, V p j • f p := hRep (.inr (false,j))
  have hG (j : AxisIndex A.Ports) : b j =ᵐ[volume] ∑ p, G p j • f p := hRep (.inr (true,j))
  have hMix' (i : k.Ports) (s : Bool) :
      a (i,s) =ᵐ[volume] ∑ j, stationArrayMixMatrix A j i • b (j,s) := by
    rw [stationArrayMixMatrix_selected]
    exact hMix i s
  have hShiftA : Shift (fun i => a (i,false)) (fun i => a (i,true)) :=
    stationArrayMix_shift A hb hMix'
  have hH (j : AxisIndex k.Ports) : a j =ᵐ[volume] ∑ p, H p j • f p := by
    rcases j with ⟨i,s⟩
    refine (hMix' i s).trans ?_
    have hExpand : (∑ j, stationArrayMixMatrix A j i • (∑ p, G p (j,s) • f p)) =
        ∑ p, H p (i,s) • f p := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_smul]
      change (∑ j, stationArrayMixMatrix A j i • G p (j,s)) • f p =
        (A.selected (fun j => G.col (j,s)) i p) • f p
      have hSelect := congrArg (fun q : AxisIndex (Fin n) → ℝ => q p)
        (stationArrayMixMatrix_selected A (fun j => G.col (j,s)) i)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply] at hSelect
      exact congrArg (fun q : ℝ => q • f p) hSelect
    rw [← hExpand]
    filter_upwards [ae_all_iff.mpr (fun j : A.Ports => hG (j,s))] with x hx
    simp only [Finset.sum_apply, Pi.smul_apply, hx]
  have hBound {κ : Type} [Fintype κ] {g : AxisIndex κ → Amp}
      {P : Matrix (AxisIndex (Fin n)) (AxisIndex κ) ℝ}
      (hP : ∀ j, g j =ᵐ[volume] ∑ p, P p j • f p)
      {r : ℝ} (hr : 0 ≤ r) (hg : stationSynthesisBound g r) : ‖P‖ ≤ Real.sqrt 2*r :=
    (stationMomentCoordinates f hNorm g P hP hr hg).2
  have hDifference {κ : Type} [Fintype κ] {g g' : AxisIndex κ → Amp}
      {P P' : Matrix (AxisIndex (Fin n)) (AxisIndex κ) ℝ}
      (hP : ∀ j, g j =ᵐ[volume] ∑ p, P p j • f p)
      (hP' : ∀ j, g' j =ᵐ[volume] ∑ p, P' p j • f p)
      (hg : stationSynthesisBound (g-g') δ) : ‖P-P'‖ ≤ Real.sqrt 2*δ := by
    refine hBound (fun j => ?_) hδ hg
    simpa only [Pi.sub_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib] using
      (hP j).sub (hP' j)
  refine ⟨n,f,U,H,V,G,hf,hI,hU,hV,
    sharpChart_symplectic hf hu U hU, sharpChart_symplectic hf hShiftA H hH,
    sharpChart_symplectic hf hb G hG, ?_, fun _ _ => rfl,
    hBound hU hM huM, hBound hH hM haM, hBound hV hM hvM, hBound hG hM hbM,
    hDifference hU hH hErr, hDifference hV hG hErr'⟩
  intro g D
  exact sharpChart_symplectic hf (hRow g) D (fun j => hV (j.1.val,j.2))

end QG.Scalar.Measurements.Stations
