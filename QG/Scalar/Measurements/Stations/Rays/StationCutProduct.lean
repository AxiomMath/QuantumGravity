import QG.Scalar.Measurements.Stations.Rays.StationCutList
import QG.Scalar.Measurements.Stations.Rays.StationCapCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutSpace

/-! Simultaneous smooth approximation in the finite product of the radial cut spaces. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open private stationPolarMode stationPolarMode_injective stationPolarMode_notOrdinary
  from QG.Scalar.Measurements.Stations.Ward.StationModePairs

set_option autoImplicit false

variable {b : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

def stationCutIndex : StationCutSlot S P → ModeIndex :=
  Sum.elim (fun j => j.val) (fun q => seedMasterHighPair q.1.val.1.property q.1.val.2 q.2)

private theorem stationCutIndex_injective (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    Function.Injective (stationCutIndex (S := S) (P := P)) := by
  rintro (j | ⟨m, i⟩) (k | ⟨n, l⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have he : j.val = stationPolarMode (n.val, l) := h
    exact (stationPolarMode_notOrdinary n.val l (he ▸ ho j.val j.property)).elim
  · have he : k.val = stationPolarMode (m.val, i) := h.symm
    exact (stationPolarMode_notOrdinary m.val i (he ▸ ho k.val k.property)).elim
  · have he : (m.val, i) = (n.val, l) := stationPolarMode_injective h
    have hi : i = l := congrArg Prod.snd he
    exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst he)) hi)

def stationCutProduct (hb : 0 < b) (positive : Bool)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) : Submodule ℝ (StationCutList b S P) :=
  ⨅ i : StationCutSlot S P,
    (stationCutSpace b hb (order positive (stationCutIndex i))).comap
      (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : StationCutSlot S P => StationCutMode b) i)

theorem stationCutProduct_mem (hb : 0 < b) (positive : Bool) (X : StationCutList b S P) :
    X ∈ stationCutProduct hb positive S P ↔ ∀ i : StationCutSlot S P,
      X i ∈ stationCutSpace b hb (order positive (stationCutIndex i)) := by
  simp only [stationCutProduct, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem stationCutProduct_closed (hb : 0 < b) (positive : Bool)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    IsClosed (stationCutProduct hb positive S P : Set (StationCutList b S P)) := by
  let C (i : StationCutSlot S P) := stationCutSpace b hb (order positive (stationCutIndex i))
  have he :
      (stationCutProduct hb positive S P : Set (StationCutList b S P)) =
        ⋂ i : StationCutSlot S P, (fun X : StationCutList b S P => X i) ⁻¹' (C i : Set (StationCutMode b)) := by
    ext X
    simp only [SetLike.mem_coe, stationCutProduct_mem, Set.mem_iInter, Set.mem_preimage, C]
  rw [he]
  exact isClosed_iInter fun i => (stationCutSpace_closed hb _).preimage
    (PiLp.continuous_apply 2 (fun _ : StationCutSlot S P => StationCutMode b) i)

def stationCutData (b : ℝ) (positive : Bool) (S : Finset ModeIndex)
    (P : Finset StationPolarIndex) (f π : Profile) : StationCutList b S P :=
  WithLp.toLp 2 fun i : StationCutSlot S P => stationCutMode b
    (order positive (stationCutIndex i)) (f (stationCutIndex i)) (π (stationCutIndex i))

theorem stationCutProduct_dense (hb : 0 < b) (positive : Bool)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {X : StationCutList b S P} (hX : X ∈ stationCutProduct hb positive S P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f π : Profile, StationSmoothCut f π ∧ ‖X - stationCutData b positive S P f π‖ < ε := by
  let N : ℝ := Fintype.card (StationCutSlot S P)
  let δ := ε / (N + 1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN₁ : 0 < N + 1 := add_pos_of_nonneg_of_pos hN zero_lt_one
  have hδ : 0 < δ := div_pos hε hN₁
  have hδε : (N + 1) * δ = ε := mul_div_cancel₀ ε hN₁.ne'
  have hδle : δ ≤ ε := by
    calc
      δ = 1 * δ := (one_mul δ).symm
      _ ≤ (N + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN) hδ.le
      _ = ε := hδε
  have hmem := (stationCutProduct_mem hb positive X).1 hX
  choose fi πi hfi hπi hzero hnear using fun i => stationCutSpace_dense hb _ (hmem i) hδ
  have hinj := stationCutIndex_injective (P := P) ho
  let f : Profile := Function.extend stationCutIndex fi 0
  let π : Profile := Function.extend stationCutIndex πi 0
  have hf (i : StationCutSlot S P) : f (stationCutIndex i) = fi i := hinj.extend_apply fi 0 i
  have hπ (i : StationCutSlot S P) : π (stationCutIndex i) = πi i := hinj.extend_apply πi 0 i
  refine ⟨f, π, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i : StationCutSlot S P, stationCutIndex i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hf, hπ]
      exact ⟨hfi i, hπi i, hzero i⟩
    · have hf₀ : f j = 0 := Function.extend_apply' fi (0 : Profile) j hj
      have hπ₀ : π j = 0 := Function.extend_apply' πi (0 : Profile) j hj
      rw [hf₀, hπ₀]
      exact ⟨contDiff_const, contDiff_const, 1, zero_lt_one, fun _ _ => ⟨rfl, rfl⟩⟩
  · let D := X - stationCutData b positive S P f π
    have hc (i : StationCutSlot S P) : ‖D i‖ ≤ δ := by
      simpa only [D, PiLp.sub_apply, stationCutData, PiLp.toLp_apply, hf, hπ] using (hnear i).le
    change ‖D‖ < ε
    apply (sq_lt_sq₀ (norm_nonneg D) hε.le).1
    calc
      ‖D‖ ^ 2 = ∑ i : StationCutSlot S P, ‖D i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ D
      _ ≤ ∑ _ : StationCutSlot S P, δ ^ 2 :=
        Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hδ.le).2 (hc i)
      _ = N * δ ^ 2 := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < (N + 1) * δ ^ 2 :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right N zero_lt_one) (pow_pos hδ 2)
      _ = ε * δ := by rw [pow_two, ← mul_assoc, hδε]
      _ ≤ ε ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hδle hε.le

end QG.Scalar.Measurements.Stations
