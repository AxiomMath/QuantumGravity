import QG.Boson.White

/-! Real frame combinations and orthogonal truncations. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace QG.Boson
open ScalarModel

variable (b : WhiteBasis) {n : ℕ}

def assemble (a : Fin n → ℝ) : realFrameSpace := ∑ i, a i • b i.val

def readout (n : ℕ) (u : realFrameSpace) : Fin n → ℝ := fun i => ⟪b i.val,u⟫_ℝ

def project (n : ℕ) (u : realFrameSpace) : realFrameSpace := assemble b (readout b n u)

theorem assemble_add (a c : Fin n → ℝ) :
    assemble b (a + c) = assemble b a + assemble b c := by
  simp [assemble, add_smul, Finset.sum_add_distrib]

theorem assemble_inner (a : Fin n → ℝ) (u : realFrameSpace) :
    ⟪assemble b a,u⟫_ℝ = ∑ i, a i * readout b n u i := by
  rw [assemble, sum_inner]
  exact Finset.sum_congr rfl fun i _ => real_inner_smul_left (b i.val) u (a i)

theorem readout_assemble (a : Fin n → ℝ) : readout b n (assemble b a) = a := by
  funext i
  rw [readout, real_inner_comm, assemble_inner]
  have h (j : Fin n) : readout b n (b i.val) j = if j = i then 1 else 0 := by
    simp only [readout, orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj]
  simp [h, mul_ite]

theorem assemble_square (a : Fin n → ℝ) : ⟪assemble b a, assemble b a⟫_ℝ = ∑ i, a i ^ 2 := by
  rw [assemble_inner, readout_assemble]
  simp only [sq]

theorem project_tendsto (u : realFrameSpace) :
    Tendsto (fun n => project b n u) atTop (𝓝 u) := by
  have h := (b.hasSum_repr u).tendsto_sum_nat
  apply h.congr
  intro m
  rw [project, assemble, ← Fin.sum_univ_eq_sum_range]
  simp only [readout, b.repr_apply_apply]
  rfl

theorem frameRep_real_smul (t : ℝ) (v : realFrameSpace) :
    frameRep (t • v : realFrameSpace) =ᵐ[volume] t • frameRep v := by
  filter_upwards [Lp.coeFn_smul t (v : RealFrameAmbient)] with k hk
  exact congrArg WithLp.ofLp hk

theorem frameRep_assemble (a : Fin n → ℝ) :
    frameRep (assemble b a) =ᵐ[volume] combination (frame b) a := by
  unfold assemble combination
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact realFrame_rep_zero
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (frameRep_add _ _).trans ((frameRep_real_smul _ _).add hs)

theorem combination_valid (a : Fin n → ℝ) : Amplitude (combination (frame b) a) := by
  refine ⟨fun i => ?_, ?_⟩
  · apply ((frameRep_real (assemble b a)).1.1 i).ae_eq
    filter_upwards [frameRep_assemble b a] with k hk using congrFun hk i
  filter_upwards [(frameRep_real (assemble b a)).1.2, frameRep_assemble b a] with k hk he
  exact he ▸ hk

theorem shift_config_iff {f : Amp} (hf : Amplitude f) :
    shift f = 0 ↔ ∃ u : realFrameSpace, configuration u =ᵐ[volume] f := by
  constructor
  · intro hz
    have hr : RealSection (rotateScalar f) := by
      refine ⟨rotate_valid hf, ?_⟩
      have ha := shift_rep hf
      rw [hz] at ha
      filter_upwards [ha.symm.trans realFrame_rep_zero] with k hk
      change -Complex.I • (rotateScalar f k - realMate (rotateScalar f) k) = 0 at hk
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hk).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))).symm
    exact ⟨realFrameOfAmp _ hr, (undo_congr (realFrameOfAmp_rep _ hr)).trans
      (EventuallyEq.of_eq (undo_rotate _))⟩
  rintro ⟨u, hu⟩
  apply ext_inner_left ℝ
  intro v
  rw [shift_inner v hf, ← realFrame_pair_congr EventuallyEq.rfl hu, config_pair,
    Complex.ofReal_im, mul_zero, inner_zero_right]

end QG.Boson
