import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! The smooth packet family consisting of a single packet in a compact hard set. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

theorem zero_off_compact {n : ℕ} {P : Set (Shell n)} {u : Sector n}
    (hP : IsCompact P) (hs : supported P u)
    (hc : ∀ i, Continuous (fun p => u p i)) (p : Shell n) (hp : p ∉ P) (i : Spins n) :
    u p i = 0 := by
  have hOpen : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have h : (fun q => u q i) =ᵐ[(volume : Measure (Shell n)).restrict Pᶜ] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hOpen.measurableSet]
    exact hs.2.mono fun q hq hqP => congrFun (hq hqP) i
  exact Measure.eqOn_open_of_ae_eq h hOpen (hc i).continuousOn continuousOn_const hp

private theorem compactSupport_of_zero_off {n : ℕ} {P : Set (Shell n)} {g : Shell n → ℂ}
    (hP : IsCompact P) (hg : ∀ p ∉ P, g p = 0) : HasCompactSupport g := by
  refine hP.of_isClosed_subset isClosed_closure (closure_minimal ?_ hP.isClosed)
  intro p hp
  by_contra h
  exact hp (hg p h)

private theorem screen_everywhere {n : ℕ} {u : Sector n} (hu : Ordered u)
    (hc : ∀ i, Continuous (fun p => u p i)) (k : Shell n) (i : Spins n) (j : Fin n) :
    Screen (k j) (fun b => u k (Function.update i j b)) := by
  let E := {p : Shell n | Screen (p j) (fun b => u p (Function.update i j b))}
  have hclosed : IsClosed E := by
    simp only [E, Screen, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (hc _) (hc _)).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_finsetSum _ fun a _ => hc _) continuous_const
    · refine isClosed_iInter fun b => isClosed_eq (continuous_finsetSum _ fun a _ => ?_)
        continuous_const
      exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ a).comp
        (continuous_apply j))).mul (hc _)
  have hdense : Dense E := Measure.dense_of_ae (hu.2.mono fun p hp => hp i j)
  exact (closure_minimal Set.Subset.rfl hclosed) (hdense k)

private theorem ordered_cartesian_of_compact {n : ℕ} (c : Constants)
    {P : Set (Shell n)} {u : Sector n} (hP : IsCompact P) (hleg : ∀ p ∈ P, ∀ i, p i ≠ 0)
    (hu : Ordered u) (hc : ∀ i, Continuous (fun p => u p i))
    (hzero : ∀ p ∉ P, ∀ i, u p i = 0) : Ordered (cartesian c u) := by
  let scale : Shell n ≃ₜ Shell n := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
  have hscale (k : Shell n) : scale k = c.hbar • k := rfl
  have hQ : IsCompact (scale ⁻¹' P) := scale.isCompact_preimage.mpr hP
  have hzero' (k : Shell n) (hk : k ∉ scale ⁻¹' P) (i : Spins n) :
      cartesian c u k i = 0 := by
    simp [cartesian, ← hscale, hzero (scale k) hk i]
  have hjac : Continuous (fun k : Shell n => (jac c (scale k) : ℂ)) := by
    have hj : Continuous (fun k : Shell n => jac c k) := by
      unfold jac
      exact continuous_finsetProd _ fun j _ =>
        Real.continuous_sqrt.comp ((continuous_const.mul (continuous_apply j).norm).div_const _)
    exact Complex.continuous_ofReal.comp (hj.comp scale.continuous)
  refine ⟨fun i => ?_, Eventually.of_forall fun k i j => ?_⟩
  · have hcont : Continuous (fun k : Shell n => cartesian c u k i) := by
      refine continuous_iff_continuousAt.mpr fun k => ?_
      by_cases hk : k ∈ scale ⁻¹' P
      · have hj : 0 < jac c (scale k) := by
          unfold jac
          exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
            (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hleg (scale k) hk j)))
              (pow_pos c.quantum _))
        change ContinuousAt (fun k => u (scale k) i / (jac c (scale k) : ℂ)) k
        exact ((hc i).comp scale.continuous).continuousAt.div hjac.continuousAt
          (Complex.ofReal_ne_zero.mpr hj.ne')
      · have hconst : ContinuousAt (fun _ : Shell n => (0 : ℂ)) k := continuousAt_const
        refine hconst.congr_of_eventuallyEq ?_
        filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hk] with q hq
        exact hzero' q hq i
    exact hcont.memLp_of_hasCompactSupport (compactSupport_of_zero_off hQ (fun k hk => hzero' k hk i))
  · have hs := screen_of_smul c.quantum.ne'
      (screen_everywhere hu hc (c.hbar • k) i j)
    have heq : (fun b => cartesian c u k (Function.update i j b)) =
        (jac c (c.hbar • k) : ℂ)⁻¹ • (fun b => u (c.hbar • k) (Function.update i j b)) := by
      funext b
      simp only [cartesian, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact Boson.screen_smul _ hs

theorem smooth_singleton {n : ℕ} (c : Constants) {P : Set (Shell n)} {u : Sector n}
    (hP : IsCompact P) (hleg : ∀ p ∈ P, ∀ i, p i ≠ 0) (hs : supported P u)
    (hc : ∀ i (m : ℕ), ContDiff ℝ m fun p => u p i) : SmoothPackets c {u} P := by
  classical
  have hcont (i : Spins n) : Continuous (fun p => u p i) := (hc i 0).continuous
  have hzero := zero_off_compact hP hs hcont
  have hcompact (i : Spins n) : HasCompactSupport (fun p => u p i) :=
    compactSupport_of_zero_off hP (fun p hp => hzero p hp i)
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact ⟨hs, ordered_cartesian_of_compact c hP hleg hs.1 hcont hzero, hc⟩
  · intro m
    have hbound (i : Spins n) : ∃ B : ℝ, ∀ p, ‖iteratedFDeriv ℝ m (fun q => u q i) p‖ ≤ B :=
      ((hc i m).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
        ((hcompact i).iteratedFDeriv m)
    choose B hB using hbound
    refine ⟨Finset.univ.sup' ⟨fun _ => sc, Finset.mem_univ _⟩ B, ?_⟩
    intro v hv i p
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact (hB i p).trans (Finset.le_sup' B (Finset.mem_univ i))

end QG.Scalar.Scattering
