import QG.Scalar.Laboratory.Dials.DialCompactStock
import QG.Scalar.Laboratory.Dials.LabCircleFourierCompact
import QG.Scalar.Laboratory.Dials.LabCircleOpening

/-! Joint selection of the finite preparation stock and the physical
Haar L² projection on compact families of reached clock profiles. -/

noncomputable section

open AddCircle MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step Frequency)

local instance labCommonStockPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

private theorem labStock_Lp_error {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [CompactSpace α] [BorelSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (Q : Op x.H) (F : C(α, x.H.E)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ z, ‖F z - Q (F z)‖ ≤ η) :
    let g := ContinuousMap.toLp 2 μ ℂ F
    ‖g - Q.compLp g‖ ≤ η := by
  dsimp only
  let g := ContinuousMap.toLp 2 μ ℂ F
  have hAE : ∀ᵐ z ∂μ, ‖(g - Q.compLp g) z‖ ≤ η := by
    filter_upwards [Lp.coeFn_sub g (Q.compLp g), Q.coeFn_compLp g,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F] with z hz hq hf
    rw [hz, Pi.sub_apply, hq]
    change ‖((ContinuousMap.toLp 2 μ ℂ) F) z - Q (((ContinuousMap.toLp 2 μ ℂ) F) z)‖ ≤ η
    rw [hf]
    exact h z
  have hμ : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal, measure_univ]
  simpa only [hμ, NNReal.coe_one, Real.one_rpow, one_mul] using Lp.norm_le_of_ae_bound hη hAE

namespace DialPacketCore

/-- The finite bank uses the original one-quantum column following its
stock projection. -/
theorem slice_toDialBank_column (P : DialPacketCore T f)
    (V : Submodule ℂ T.rem.E) [Module.Finite ℂ V] (hV : V ≤ P.space)
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l, pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (s : Preset) (k : Frequency r) (v : x.H.E) :
    let B := (P.slice V hV).toDialBank hs hd
    B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  let z : (finiteStock V).E := (P.slice V hV).empty.toContinuousLinearMap.adjoint v
  change T.V (occupiedClock (s, k) false) (z : T.rem.E) =
    T.V (occupiedClock (s, k) false)
      ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 (z : T.rem.E)))
  rw [Recognition.adjointIso]

/-- Select the original bank with its stock inside an approximating
packet subspace, retaining the simultaneous Haar and occupation laws. -/
theorem exists_bank_prepared_for_profiles_with_columns_within (P : DialPacketCore T f)
    (G : Submodule ℂ T.rem.E) (hGP : G ≤ P.space)
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l, pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (u : Bool → ℕ → T.rem.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    (hU : ∀ b j, u b j ∈ closure (G : Set T.rem.E))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : Z → C(AddCircle (16 : ℝ), x.H.E)) (hF : Continuous F)
    (hApprox : ∀ z a, F z a ∈ closure (T.V 0 '' (G : Set T.rem.E)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ B : DialBank x r, B.f = f ∧ B.Q ≠ 0 ∧ (∀ v, B.Q v ∈ T.V 0 '' (G : Set T.rem.E)) ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.Q (T.V 0 (u b j))‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      (∀ z, let g := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (F z)
        ‖g - B.Q.compLp g‖ ≤ η) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  let E : Z × AddCircle (16 : ℝ) → x.H.E := fun q => F q.1 q.2
  have hE : Continuous E := (hF.comp continuous_fst).eval continuous_snd
  have hK : IsCompact (range E) := isCompact_range hE
  have hK0 : range E ⊆ closure (T.V 0 '' (G : Set T.rem.E)) := by
    rintro _ ⟨⟨z, a⟩, rfl⟩
    exact hApprox z a
  obtain ⟨W, hWfin, hW, hNonzero, hPrep, hProfile⟩ :=
    P.exists_slice_prepared_of_compact_within G hGP u hu hU hK hK0 hε hη
  let A := P.slice W (hW.trans hGP)
  let B := A.toDialBank hs hd
  refine ⟨B, rfl, hNonzero, ?_, hPrep, ?_, P.slice_toDialBank_column W (hW.trans hGP) hs hd⟩
  · intro v
    let z : W := A.empty.toContinuousLinearMap.adjoint v
    exact ⟨z, hW z.property, rfl⟩
  · intro z
    apply labStock_Lp_error _ B.Q (F z) hη.le
    intro a
    exact hProfile _ (mem_range_self (z, a))

/-- The same nonzero stock controls both reset presentations and the
compact family of physical Haar profiles, and its columns factor
through the original uncompressed occupation columns. -/
theorem exists_bank_prepared_for_profiles_with_columns (P : DialPacketCore T f)
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l, pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (u : Bool → ℕ → T.rem.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : Z → C(AddCircle (16 : ℝ), x.H.E)) (hF : Continuous F)
    (hZero : ∀ z a, F z a ∈ range (T.V 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ B : DialBank x r, B.f = f ∧ B.Q ≠ 0 ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.Q (T.V 0 (u b j))‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      (∀ z, let g := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (F z)
        ‖g - B.Q.compLp g‖ ≤ η) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  have hApprox z a : F z a ∈ closure (T.V 0 '' (P.space : Set T.rem.E)) := by
    obtain ⟨v, hv⟩ := hZero z a
    rw [← hv]
    exact mem_closure_image (T.V 0).continuous.continuousAt (P.dense v)
  obtain ⟨B, hf, hNZ, _, hPrep, hProf, hCol⟩ :=
    P.exists_bank_prepared_for_profiles_with_columns_within P.space le_rfl hs hd u hu
      (fun _ _ => P.dense _) F hF hApprox hε hη
  exact ⟨B, hf, hNZ, hPrep, hProf, hCol⟩

/-- The same nonzero stock approximates both square-summable reset
presentations and every member of a compact family of translated
profiles in the circle's probability Haar L² norm. -/
theorem exists_bank_prepared_for_profiles (P : DialPacketCore T f)
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l, pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (u : Bool → ℕ → T.rem.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : Z → C(AddCircle (16 : ℝ), x.H.E)) (hF : Continuous F)
    (hZero : ∀ z a, F z a ∈ range (T.V 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ B : DialBank x r, B.f = f ∧ B.Q ≠ 0 ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.Q (T.V 0 (u b j))‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      ∀ z, let g := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (F z)
        ‖g - B.Q.compLp g‖ ≤ η := by
  obtain ⟨B, hf, hNonzero, hPrep, hProfile, _⟩ :=
    P.exists_bank_prepared_for_profiles_with_columns hs hd u hu F hF hZero hε hη
  exact ⟨B, hf, hNonzero, hPrep, hProfile⟩

end DialPacketCore
end QG.Scalar.Laboratory
