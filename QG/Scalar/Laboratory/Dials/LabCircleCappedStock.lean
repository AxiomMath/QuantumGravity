import QG.Scalar.Laboratory.Dials.LabCircleCommonStock

/-! A prescribed free-energy cap on the common finite zero-clock stock. -/

noncomputable section

open AddCircle MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Laboratory.DialPacketCore

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Frequency)

local instance : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

/-- The original smooth finite packet core in the exact closed energy band. -/
def cappedSpace (P : DialPacketCore T f) (D : ℝ) : Submodule ℂ T.rem.E where
  carrier := {v | v ∈ P.space ∧ x.F.energy.P (Iic D) (T.V 0 v) = T.V 0 v}
  zero_mem' := ⟨P.space.zero_mem, by rw [map_zero, map_zero]⟩
  add_mem' hv hu := ⟨P.space.add_mem hv.1 hu.1, by rw [map_add, map_add, hv.2, hu.2]⟩
  smul_mem' a _ hv := ⟨P.space.smul_mem a hv.1, by rw [map_smul, map_smul, hv.2]⟩

theorem cappedSpace_le (P : DialPacketCore T f) (D : ℝ) : P.cappedSpace D ≤ P.space :=
  fun _ hv => hv.1

theorem cappedSpace_energy_fixed (P : DialPacketCore T f) (D : ℝ) {v : T.rem.E}
    (hv : v ∈ P.cappedSpace D) : x.F.energy.P (Iic D) (T.V 0 v) = T.V 0 v :=
  hv.2

/-- Capped approximation in the remainder and in the physical norm
are equivalent on the original zero column. -/
theorem mem_closure_cappedSpace_iff (P : DialPacketCore T f) (D : ℝ) (v : T.rem.E) :
    v ∈ closure (P.cappedSpace D : Set T.rem.E) ↔
      T.V 0 v ∈ closure (T.V 0 '' (P.cappedSpace D : Set T.rem.E)) := by
  rw [(T.V 0).isometry.isEmbedding.closure_eq_preimage_closure_image]
  rfl

/-- No norm limit of the capped physical packets can have a component
outside the same original spectral cap. -/
theorem closure_cappedSpace_energy_fixed (P : DialPacketCore T f) (D : ℝ) {v : x.H.E}
    (hv : v ∈ closure (T.V 0 '' (P.cappedSpace D : Set T.rem.E))) :
    x.F.energy.P (Iic D) v = v := by
  refine closure_minimal (s := T.V 0 '' (P.cappedSpace D : Set T.rem.E))
    (t := {u | x.F.energy.P (Iic D) u = u}) ?_
    (isClosed_eq (x.F.energy.P (Iic D)).continuous continuous_id) hv
  rintro _ ⟨u, hu, rfl⟩
  exact P.cappedSpace_energy_fixed D hu

/-- Capped-packet closure on the two reset presentations and the compact
family of physical profiles supplies one common bank, with the original
sharp cutoff and the exact occupation factorization. -/
theorem exists_bank_prepared_for_profiles_with_columns_at_cap (P : DialPacketCore T f)
    (D : ℝ) (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l, pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (u : Bool → ℕ → T.rem.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    (hU : ∀ b j, u b j ∈ closure (P.cappedSpace D : Set T.rem.E))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : Z → C(AddCircle (16 : ℝ), x.H.E)) (hF : Continuous F)
    (hApprox : ∀ z a, F z a ∈ closure (T.V 0 '' (P.cappedSpace D : Set T.rem.E)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ B : DialBank x r, B.f = f ∧ B.Q ≠ 0 ∧
      (∀ v, B.Q v ∈ T.V 0 '' (P.cappedSpace D : Set T.rem.E)) ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.Q (T.V 0 (u b j))‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      (∀ z, let g := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (F z)
        ‖g - B.Q.compLp g‖ ≤ η) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  obtain ⟨B, hf, hNZ, hRange, hPrep, hProfiles, hCol⟩ :=
    P.exists_bank_prepared_for_profiles_with_columns_within (P.cappedSpace D)
      (P.cappedSpace_le D) hs hd u hu hU F hF hApprox hε hη
  refine ⟨B, hf, hNZ, hRange, fun v => ?_, hPrep, hProfiles, hCol⟩
  obtain ⟨a, ha, h⟩ := hRange v
  rw [← h]
  exact P.cappedSpace_energy_fixed D ha

end QG.Scalar.Laboratory.DialPacketCore
