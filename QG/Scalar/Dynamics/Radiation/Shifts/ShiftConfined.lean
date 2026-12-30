import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSeries
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSeparation
import QG.Scalar.Scattering.Transport.FieldCutSpan

/-! The partial maps in a unitary completion need not have disjoint source
and target chains. Bound their product before splitting the unitary change. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private face_energy_read selected_unique from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private window_annihilates from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftWindows
open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

variable {c : Constants} {R : ShiftRows c} {T U : Op completedHilbert}

def Under (R : ShiftRows c) (A : ℝ) (v : completedHilbert.E) : Prop :=
  Supported (base c) v (fun _ k σ => (freeTotal c.hbar k).1 ≤ A ∨
    ∃ i, R.Selected i k σ ∧ r i.2.1 ≤ A)

def Confined (R : ShiftRows c) (T : Op completedHilbert) : Prop :=
  ∃ K ≥ (1 : ℝ), ∀ {A : ℝ}, 1 ≤ A → ∀ v, R.Under A v ∨ R.Clear A v → R.Under (K*A) (T v)

theorem Under.mono {A B : ℝ} {v : completedHilbert.E} (hv : R.Under A v)
    (hAB : A ≤ B) : R.Under B v := by
  intro n
  filter_upwards [hv n] with k hk σ hn
  rcases hk σ hn with he | ⟨i,hi,hp⟩
  · exact Or.inl (he.trans hAB)
  · exact Or.inr ⟨i,hi,hp.trans hAB⟩

theorem Confined.add (hT : R.Confined T) (hU : R.Confined U) : R.Confined (T+U) := by
  obtain ⟨K,hK,hT⟩ := hT
  obtain ⟨M,hM,hU⟩ := hU
  refine ⟨max K M,hK.trans (le_max_left ..),?_⟩
  intro A hA v hv
  have ha := zero_le_one.trans hA
  exact seed_add_support ((hT hA v hv).mono (mul_le_mul_of_nonneg_right (le_max_left ..) ha))
    ((hU hA v hv).mono (mul_le_mul_of_nonneg_right (le_max_right ..) ha))

theorem Confined.mul (hT : R.Confined T) (hU : R.Confined U) : R.Confined (T*U) := by
  obtain ⟨K,hK,hT⟩ := hT
  obtain ⟨M,hM,hU⟩ := hU
  refine ⟨K*M,one_le_mul_of_one_le_of_one_le hK hM,?_⟩
  intro A hA v hv
  rw [mul_assoc]
  exact hT (one_le_mul_of_one_le_of_one_le hM hA) _ (Or.inl (hU hA v hv))

theorem Confined.change {X : Unitary completedHilbert completedHilbert}
    (h : R.Confined (unitaryOp X - 1)) : R.Change X := by
  obtain ⟨K,hK,h⟩ := h
  apply change_of_support hK
  intro A hA v hv
  apply h hA v
  refine hv.imp_left fun hcap n => ?_
  have hRead := face_energy_read (c := c) (measurableSet_Iic (a := A)) v n
  unfold ShiftCap at hcap
  rw [hcap] at hRead
  filter_upwards [hRead] with k hk σ hn
  left
  by_contra he
  exact hn ((hk σ).trans (ite_eq_right he))

private theorem under_weak_sum {ι : Type} {A : ℝ} {v : completedHilbert.E}
    (u : ι → completedHilbert.E) (h : ∀ w, HasSum (fun i => ⟪u i,w⟫_ℂ) ⟪v,w⟫_ℂ)
    (hu : ∀ i, R.Under A (u i)) : R.Under A v := by
  have hv : v ∈ (Submodule.span ℂ (range u)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro w hw
    apply inner_eq_zero_symm.mp
    apply (h w).unique
    exact hasSum_zero.congr_fun fun i =>
      (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span (mem_range_self i))
  intro n
  refine ae_all_iff.mpr fun σ => fieldCut_span_support (x := base c) σ _ ?_ hv
  rintro _ ⟨i,rfl⟩
  exact (hu i n).mono fun _ hk => hk σ

/-- Before a correction the ordinary bound or a surviving row price
controls every active radius, also at the overlap below the fixed floor. -/
private theorem face_input (hr : R.Enclosed) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ {A : ℝ}, 1 ≤ A → ∀ v, R.Under A v ∨ R.Clear A v →
      Supported (base c) v (fun n k σ => ∀ j, R.Face B j n k σ → r j ≤ C*A) := by
  obtain ⟨D,hD,hSep⟩ := hr.separation
  refine ⟨B*(2*D),one_le_mul_of_one_le_of_one_le hB
    (one_le_mul_of_one_le_of_one_le (by norm_num) hD),?_⟩
  intro A hA v hv n
  have hb := zero_le_one.trans hB
  have hDA := one_le_mul_of_one_le_of_one_le hD hA
  have hA' := le_mul_of_one_le_left (zero_le_one.trans hA) hD
  have hD' := le_mul_of_one_le_right (zero_le_one.trans hD) hA
  have hEnergy {k : Shell n} {σ : Spins n} {j : ℕ} (hf : R.Face B j n k σ)
      (he : (freeTotal c.hbar k).1 ≤ D*A) : r j ≤ B*(2*D)*A :=
    hf.1.trans ((mul_le_mul_of_nonneg_left
      (show 1+(freeTotal c.hbar k).1 ≤ 2*(D*A) by linarith only [he,hDA]) hb).trans_eq (by ring))
  have hPrice {i j : ℕ} (hj : r j ≤ B*r i) (hi : r i ≤ A) : r j ≤ B*(2*D)*A :=
    hj.trans ((mul_le_mul_of_nonneg_left
      (show r i ≤ 2*(D*A) by linarith only [hi,hA',hDA]) hb).trans_eq (by ring))
  rcases hv with h | h
  · filter_upwards [h n,hSep v n] with k hk hs σ hn j hf
    rcases hk σ hn with he | ⟨i,hi,hp⟩
    · exact hEnergy hf (he.trans hA')
    rcases hf.2 with ⟨hl,_⟩ | ⟨l,hl,hj,_⟩
    · exact hEnergy hf ((hs σ hn hl i hi).trans hD')
    · rw [selected_unique R hl hi] at hj
      exact hPrice hj hp
  · filter_upwards [h.1 n,R.priced_iff_supported.mp h.2 n] with k hk hp σ hn j hf
    rcases hf.2 with ⟨hl,_⟩ | ⟨l,hl,hj,_⟩
    · exact (hk σ hn hl).elim
    · exact hPrice hj (hp σ hn l hl)

theorem Series.confined (h : R.Series T) (hr : R.Enclosed) : R.Confined T := by
  obtain ⟨B,hB,ι,idx,F,hSum,hSupp⟩ := h
  obtain ⟨M,hM,hFace⟩ := R.window_face hB
  obtain ⟨C,hC,hIn⟩ := face_input hr hM
  refine ⟨M*C,one_le_mul_of_one_le_of_one_le hM hC,?_⟩
  intro A hA v hv
  apply under_weak_sum (fun i => F i v) (hSum v)
  intro i
  by_cases hi : r (idx i) ≤ C*A
  · have hOut : M*r (idx i) ≤ M*C*A :=
      (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hM)).trans_eq (mul_assoc ..).symm
    intro n
    filter_upwards [(hSupp i v).1 n] with k hk σ hn
    rcases (hFace (hk σ hn)).2 with ⟨_,he⟩ | ⟨l,hl,_,hp⟩
    · exact Or.inl (he.trans hOut)
    · exact Or.inr ⟨l,hl,hp.trans hOut⟩
  · have hz : F i v = 0 := by
      apply window_annihilates (F i) (fun w => (hSupp i w).2)
      intro n
      filter_upwards [hIn hA v hv n] with k hk σ hn hw
      exact hi (hk σ hn _ (hFace hw))
    change R.Under _ (F i v)
    rw [hz]
    intro n
    filter_upwards [wave_zero completedSectors n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim

end QG.Scalar.Dynamics.Radiation.ShiftRows
