import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

/-! The ordered sector on an arbitrary pre-registration polygon chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.PolygonView
open QG.ScalarModel.BH.IdleLaw (Shape41 Order carrierE clockParticles)
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPolygonRead (coordinatesOnly jacobianWeight)
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding
  (OrderedCarrier orderedRaw orderedRaw_memLp orderedImage orderedImage_measurable
    orderedRow orderedRow_preserving laboratoryWeight polygonCoefficient rowProduct)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave
  (selectedRealized selectedRealized_joint selectedRealized_wave polygonCoefficient_aemeasurable)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen
  (ScalarClockBand Admitted admitted_sample_iff residualClear_insert_iff uniquePlacement)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree)
open private branchTotal branchTotal_eq residualTotal residualTotal_tsum_eq
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedNorm
open private tailPerm from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private ae_eq_prod_of_slices splitCoordinates insert_splitCoordinates
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private coordinates_restrict_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private carrierE_zero_iff from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private count head tail carrierFibre carrierFibre_screen polygonCoefficient_product joined_screen
  head_tailPerm tail_tailPerm splitCoordinates_tailPerm from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

section Coefficients

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
  {shape : Shape41 → Order} [IsProbabilityMeasure μ] (A : Chart s μ shape)

private abbrev sectorWave (V : Lp x.H.E 2 (polygonMeasure μ)) (n : ℕ)
    (q : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n) (σ : Spins n) :=
  (selectedRealized x).F.wave n (V q.1) q.2 σ

omit [IsProbabilityMeasure μ] in
private theorem selected_screen (V : Lp x.H.E 2 (polygonMeasure μ)) (n : ℕ) :
    ∀ᵐ q : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n ∂(polygonMeasure μ).prod volume,
      ∀ (σ : Spins n) (i : Fin n), Screen (q.2 i) (fun a => sectorWave (x := x) V n q (Function.update σ i a)) := by
  let f (σ : Spins n) (i : Fin n) (a : Component) (q : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n) :=
    sectorWave (x := x) V n q (Function.update σ i a)
  have hm (σ : Spins n) (i : Fin n) (a : Component) : AEMeasurable (f σ i a)
      ((polygonMeasure μ).prod volume) :=
    selectedRealized_joint x (Lp.memLp V) n _
  have hsym (σ : Spins n) (i : Fin n) (a b : Axis) :
      f σ i (tt a b) =ᵐ[(polygonMeasure μ).prod volume] f σ i (tt b a) := by
    apply ae_eq_prod_of_slices (hm _ _ _) (hm _ _ _)
    exact ae_of_all _ fun q => ((selectedRealized x).F.valid n (V q)).2.2.mono
      fun k hk => (hk σ i).1 a b
  have htrace (σ : Spins n) (i : Fin n) :
      (fun q => ∑ a : Axis, f σ i (tt a a) q) =ᵐ[(polygonMeasure μ).prod volume] 0 := by
    apply ae_eq_prod_of_slices (Finset.aemeasurable_fun_sum _ fun a _ => hm _ _ _) aemeasurable_const
    exact ae_of_all _ fun q => ((selectedRealized x).F.valid n (V q)).2.2.mono
      fun k hk => (hk σ i).2.1
  have htrans (σ : Spins n) (i : Fin n) (j : Axis) :
      (fun q => ∑ a : Axis, (q.2 i a : ℂ) * f σ i (tt a j) q)
        =ᵐ[(polygonMeasure μ).prod volume] 0 := by
    apply ae_eq_prod_of_slices
      (Finset.aemeasurable_fun_sum _ fun a _ => (?_ : AEMeasurable _ _).mul (hm _ _ _)) aemeasurable_const
    · exact ae_of_all _ fun q => ((selectedRealized x).F.valid n (V q)).2.2.mono
        fun k hk => (hk σ i).2.2 j
    · apply Measurable.aemeasurable
      fun_prop
  have h₁ := ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr (hsym σ i a)
  have h₂ := ae_all_iff.mpr fun σ => ae_all_iff.mpr (htrace σ)
  have h₃ := ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i => ae_all_iff.mpr (htrans σ i)
  filter_upwards [h₁, h₂, h₃] with q h₁q h₂q h₃q σ i
  exact ⟨h₁q σ i, h₂q σ i, h₃q σ i⟩

private theorem selected_tail_permute (V : Lp x.H.E 2 (polygonMeasure μ)) (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    ∀ᵐ q : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n ∂(polygonMeasure μ).prod volume,
      ∀ σ, sectorWave (x := x) V n (q.1,q.2 ∘ ρ) (σ ∘ ρ) = sectorWave (x := x) V n q σ := by
  let : SFinite (polygonMeasure μ) := by unfold polygonMeasure; infer_instance
  apply ae_all_iff.mpr
  intro σ
  have hp := (MeasurePreserving.id (polygonMeasure μ)).prod
    (QG.Boson.shell_perm_preserving ρ)
  apply ae_eq_prod_of_slices
    ((selectedRealized_joint x (Lp.memLp V) n (σ ∘ ρ)).comp_quasiMeasurePreserving hp.quasiMeasurePreserving)
    (selectedRealized_joint x (Lp.memLp V) n σ)
  exact ae_of_all _ fun q => (((selectedRealized x).F.valid n (V q)).2.1 ρ).mono
    fun k hk => hk σ

private theorem orderedRow_pull (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A)
      ((rows μ odd).restrict (A.domain odd)))
    {E : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n → Prop}
    (h : ∀ᵐ q ∂(polygonMeasure μ).prod volume, E q) :
    ∀ᵐ k ∂volume, k ∈ orderedImage A c odd n →
      (orderedRow A c odd n k).1 ∈ A.domain odd ∧
        E (coordinatesOnly (orderedRow A c odd n k).1,
          (orderedRow A c odd n k).2) := by
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let : SFinite ((rows μ odd).restrict (A.domain odd)) := by
    unfold rows
    infer_instance
  have hp := QuasiMeasurePreserving.prodMap (coordinates_restrict_qmp A odd)
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving
  have hDom := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n)))
    (μ := (rows μ odd).restrict (A.domain odd))).ae
      (ae_restrict_mem (A.measurableDomain odd))
  have hBoth := hDom.and (hp.ae h)
  exact (ae_restrict_iff' (orderedImage_measurable A c odd n)).mp
    ((orderedRow_preserving A c odd n hJ).quasiMeasurePreserving.ae
      ((withDensity_absolutelyContinuous _ _).ae_le hBoth))

omit [IsProbabilityMeasure μ] in
private theorem orderedRow_momenta (odd : Bool) (n : ℕ)
    {k : Shell (count odd+n)} (hk : k ∈ orderedImage A c odd n) :
    insertMomenta c odd (A.momenta (orderedRow A c odd n k).1)
      (orderedRow A c odd n k).2 = k := by
  change insertMomenta c odd (A.momenta (A.read odd (splitCoordinates c odd n k).1))
    (splitCoordinates c odd n k).2 = k
  have he : A.momenta (A.read odd (splitCoordinates c odd n k).1) =
      (splitCoordinates c odd n k).1 := A.rightInverse odd hk
  rw [he, insert_splitCoordinates]

private theorem orderedRaw_screen (V : Lp x.H.E 2 (polygonMeasure μ)) (z : Slot) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A)
      ((rows μ odd).restrict (A.domain odd))) :
    ∀ᵐ k : Shell (count odd+n) ∂volume, ∀ σ i, Screen (k i) fun t =>
      orderedRaw A c odd n
        (polygonCoefficient A c odd n (x := selectedRealized x) z V
          (Function.update σ i t)) k := by
  filter_upwards [orderedRow_pull (A := A) (c := c) odd n hJ (selected_screen (x := x) V n)] with k hk σ i
  by_cases hm : k ∈ orderedImage A c odd n
  · let a := (orderedRow A c odd n k).1
    let p := (orderedRow A c odd n k).2
    let R (σ : Spins n) := sectorWave (x := x) V n (coordinatesOnly a,p) σ
    let C := (Real.sqrt (laboratoryWeight A c odd a).toReal : ℂ)⁻¹
    have he : (fun t => orderedRaw A c odd n
        (polygonCoefficient A c odd n (x := selectedRealized x) z V
          (Function.update σ i t)) k) =
        fun t => C * (if A.armAt a.shape = arm z then
          (∏ j : Fin (count odd), carrierFibre A odd a j (head (Function.update σ i t) j)) *
            R (tail (Function.update σ i t)) else 0) := by
      funext t
      rw [orderedRaw, ite_eq_left hm]
      change C * polygonCoefficient A c odd n (x := selectedRealized x) z V
        (Function.update σ i t) (a,p) = _
      exact congrArg (C * ·)
        (polygonCoefficient_product A odd n z (x := selectedRealized x) V a p (Function.update σ i t))
    rw [he]
    by_cases ha : A.armAt a.shape = arm z
    · simp only [ite_eq_left ha]
      have hK := orderedRow_momenta (A := A) (c := c) odd n hm
      have hL (j : Fin (count odd)) : Screen (head k j) (carrierFibre A odd a j) := by
        rw [← hK]
        exact carrierFibre_screen A c odd n (hk hm).1 p j
      have hR (σ : Spins n) (j : Fin n) :
          Screen (tail k j) (fun t => R (Function.update σ j t)) := by
        rw [← hK]
        simpa only [tail, insertMomenta, Fin.addCases_right] using (hk hm).2 σ j
      exact QG.Boson.screen_smul C (joined_screen k _ R hL hR σ i)
    · simp only [ite_eq_right ha, mul_zero]
      exact QG.Boson.screen_zero (k i)
  · simp only [orderedRaw, ite_eq_right hm]
    exact QG.Boson.screen_zero (k i)

private theorem orderedRaw_tailPerm (V : Lp x.H.E 2 (polygonMeasure μ)) (z : Slot) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A)
      ((rows μ odd).restrict (A.domain odd))) (ρ : Equiv.Perm (Fin n)) :
    ∀ᵐ k : Shell (count odd+n) ∂volume, ∀ σ,
      orderedRaw A c odd n
        (polygonCoefficient A c odd n (x := selectedRealized x) z V (σ ∘ tailPerm ρ))
        (k ∘ tailPerm ρ) =
      orderedRaw A c odd n
        (polygonCoefficient A c odd n (x := selectedRealized x) z V σ) k := by
  filter_upwards [orderedRow_pull (A := A) (c := c) odd n hJ (selected_tail_permute (x := x) V n ρ)] with k hk σ
  have hp := splitCoordinates_tailPerm c odd n ρ k
  have hI : k ∘ tailPerm ρ ∈ orderedImage A c odd n ↔
      k ∈ orderedImage A c odd n := by
    unfold orderedImage
    simp only [mem_preimage, Function.comp_apply, hp]
  have hRow : orderedRow A c odd n (k ∘ tailPerm ρ) =
      ((orderedRow A c odd n k).1, (orderedRow A c odd n k).2 ∘ ρ) := by
    simp only [orderedRow, Function.comp_apply, hp]
    rfl
  by_cases hm : k ∈ orderedImage A c odd n
  · rw [orderedRaw, orderedRaw, ite_eq_left (hI.mpr hm), ite_eq_left hm, hRow]
    let a := (orderedRow A c odd n k).1
    let p := (orderedRow A c odd n k).2
    let C := (Real.sqrt (laboratoryWeight A c odd a).toReal : ℂ)⁻¹
    change C * polygonCoefficient A c odd n (x := selectedRealized x) z V
        (σ ∘ tailPerm ρ) (a, p ∘ ρ) =
      C * polygonCoefficient A c odd n (x := selectedRealized x) z V σ (a,p)
    rw [polygonCoefficient_product A odd n z (x := selectedRealized x) V a (p ∘ ρ),
      polygonCoefficient_product A odd n z (x := selectedRealized x) V a p,
      head_tailPerm, tail_tailPerm]
    have he : (selectedRealized x).F.wave n (V (coordinatesOnly a)) (p ∘ ρ) (tail σ ∘ ρ) =
        (selectedRealized x).F.wave n (V (coordinatesOnly a)) p (tail σ) := (hk hm).2 (tail σ)
    rw [he]

  · rw [orderedRaw, orderedRaw, ite_eq_right (mt hI.mp hm), ite_eq_right hm]

private theorem coefficient_memLp (V : Lp x.H.E 2 (polygonMeasure μ)) (z : Slot)
    (hfibre : ∀ᵐ q ∂polygonMeasure μ, V q ≠ 0 →
      A.armAt q.2.2.2 = arm z ∧
        A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    (hSet : ∀ odd, MeasurableSet (branchSet A z odd)) (odd : Bool) (n : ℕ)
    (σ : Spins (count odd+n)) :
    MemLp (polygonCoefficient A c odd n (x := selectedRealized x) z V σ) 2
      (rowProduct A odd n) := by
  let X := selectedRealized x
  have hJoint (n : ℕ) (j : Spins n) := selectedRealized_joint x (Lp.memLp V) n j
  have hRows (odd : Bool) (n : ℕ) (σ : Spins (count odd+n)) :=
    polygonCoefficient_aemeasurable A x z (Lp.memLp V) odd (hPole odd) (hSet odd) n σ
  have htot : (∑' n, residualTotal X V n (μ := μ)) ≠ ⊤ := by
    rw [residualTotal_tsum_eq X V hJoint]
    change (∫⁻ q, ENNReal.ofReal (‖V q‖ ^ 2) ∂polygonMeasure μ) ≠ ⊤
    have hf := ((Lp.memLp V).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).hasFiniteIntegral
    unfold HasFiniteIntegral at hf
    simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using hf.ne
  have hBranch : branchTotal A X z V odd n ≠ ⊤ := by
    rw [branchTotal_eq A X z V hJoint hfibre hSet hRows odd n]
    apply ne_top_of_le_ne_top (ENNReal.ne_top_of_tsum_ne_top htot n)
    exact lintegral_mono fun _ => Set.indicator_le_self' (fun _ _ => zero_le) _
  apply (memLp_two_iff_integrable_sq_norm (hRows odd n σ).aestronglyMeasurable).2
  refine ⟨(hRows odd n σ).norm.pow_const _ |>.aestronglyMeasurable, ?_⟩
  have hnorm (a : ℝ) : ‖a ^ 2‖ₑ = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  unfold HasFiniteIntegral
  simp_rw [hnorm]
  apply lt_top_iff_ne_top.mpr
  apply ne_top_of_le_ne_top hBranch
  exact Finset.single_le_sum (f := fun σ => ∫⁻ p,
      ENNReal.ofReal (‖polygonCoefficient A c odd n (x := X) z V σ p‖^2) ∂rowProduct A odd n)
    (fun _ _ => zero_le) (Finset.mem_univ σ)

omit [IsProbabilityMeasure μ] in
private theorem selected_clockFree {V : Lp x.H.E 2 (polygonMeasure μ)}
    (h : ∀ᵐ q ∂polygonMeasure μ, ClockFree x s (V q)) (n : ℕ) :
    ∀ᵐ a ∂(polygonMeasure μ).prod (volume : Measure (Shell n)), ∀ j,
      (selectedRealized x).F.wave n (V a.1) a.2 j ≠ 0 → clockParticles c (r s.1) a.2 j = ∅ := by
  apply ae_all_iff.mpr
  intro j
  let E : Set (QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n) := {a | clockParticles c (r s.1) a.2 j ≠ ∅}
  have hE : MeasurableSet E := by
    have hCharge := (QG.Scalar.Microscopic.PhysicalPolygonRead.carrierCharge_measurable (c := c) (s := s) j).fst
    change Measurable (fun k => carrierE c (r s.1) k j) at hCharge
    have hEq : E = {a : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n | carrierE c (r s.1) a.2 j ≠ 0} := by
      ext a
      exact (not_congr (carrierE_zero_iff (s := s) a.2 j)).symm
    rw [hEq]
    exact ((hCharge.comp measurable_snd) (measurableSet_singleton 0)).compl
  let F : QG.Scalar.Microscopic.PhysicalPolygonRead.Base × Shell n → ℂ := fun a => (selectedRealized x).F.wave n (V a.1) a.2 j
  have hF : AEMeasurable F ((polygonMeasure μ).prod volume) :=
    selectedRealized_joint x (Lp.memLp V) n j
  have hz : E.indicator F =ᵐ[(polygonMeasure μ).prod volume] 0 := by
    apply ae_eq_prod_of_slices (hF.indicator hE) aemeasurable_const
    filter_upwards [h] with a ha
    filter_upwards [ha n, selectedRealized_wave x n (V a)] with k hk he
    by_cases hm : (a,k) ∈ E
    · rw [Set.indicator_of_mem hm]
      exact (congrFun he j).trans (not_ne_iff.mp fun hn => hm (hk j hn))
    · exact Set.indicator_of_notMem hm _
  filter_upwards [hz] with a ha hne
  by_contra hm
  exact hne ((Set.indicator_of_mem (show a ∈ E from hm) _).symm.trans ha)

private theorem orderedRaw_admitted (z : Slot) (hband : ScalarClockBand A)
    {V : Lp x.H.E 2 (polygonMeasure μ)} (h : ∀ᵐ q ∂polygonMeasure μ, ClockFree x s (V q))
    (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    ∀ᵐ k ∂volume, ∀ σ,
      orderedRaw A c odd n (polygonCoefficient A c odd n (x := selectedRealized x) z V σ) k ≠ 0 →
      Admitted A c odd n k σ := by
  filter_upwards [orderedRow_pull (c := c) A odd n hJ (selected_clockFree (x := x) h n)] with k hk σ hn
  by_cases hm : k ∈ orderedImage A c odd n
  · let a := orderedRow A c odd n k
    let G := polygonCoefficient A c odd n (x := selectedRealized x) z V
    have hG : G σ a ≠ 0 := by
      intro hz
      apply hn
      rw [orderedRaw, ite_eq_left hm]
      change _ * G σ a = 0
      rw [hz, mul_zero]
    by_cases harm : A.armAt a.1.shape = arm z
    · have hTerm : ∃ (i : (Fin 16 → Axis × Axis) × Spins n),
          insertSpins odd i.1 i.2 = σ ∧
            (selectedRealized x).F.wave n (V (coordinatesOnly a.1)) a.2 i.2 ≠ 0 := by
        by_contra! hzero
        apply hG
        simp only [G, polygonCoefficient, harm, ite_true]
        apply Finset.sum_eq_zero
        intro i _
        split
        · rename_i hi
          rw [hzero i hi, mul_zero]
        · rfl
      obtain ⟨⟨τ, j⟩, rfl, hj⟩ := hTerm
      rw [← orderedRow_momenta (c := c) A odd n hm]
      exact (admitted_sample_iff A c hband (hk hm).1 a.2 j τ).2
        ((residualClear_insert_iff c (r s.1) odd (A.momenta a.1) a.2 j τ).2 ((hk hm).2 j hj))
    · exact False.elim (hG (by simp [G, polygonCoefficient, harm]))
  · exact False.elim (hn (by rw [orderedRaw, ite_eq_right hm]))

end Coefficients

/-- The original ordered coefficient gives a carrier on any chart with the
same scalar fibre, residual screen and measurable chart data. -/
theorem orderedCarrier {c : Constants} (x : Realized c)
    {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    [IsProbabilityMeasure μ] (A : Chart s μ shape) (V : Lp x.H.E 2 (polygonMeasure μ)) (z : Slot)
    (hfibre : ∀ᵐ q ∂polygonMeasure μ, V q ≠ 0 →
      A.armAt q.2.2.2 = arm z ∧ A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hClock : ∀ᵐ q ∂polygonMeasure μ, ClockFree x s (V q))
    (hband : ScalarClockBand A)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    (hSet : ∀ odd, MeasurableSet (branchSet A z odd)) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    OrderedCarrier (Admitted A c odd n) (fun k σ =>
      orderedRaw A c odd n (polygonCoefficient A c odd n (x := selectedRealized x) z V σ) k) where
  ordered := ⟨fun σ => orderedRaw_memLp A c odd n _ hJ
    (coefficient_memLp (x := x) A V z hfibre hPole hSet odd n σ),
    orderedRaw_screen (x := x) A V z odd n hJ⟩
  support := orderedRaw_admitted (x := x) A z hband hClock odd n hJ
  uniquePlacement := fun _ _ π => uniquePlacement A c odd n π
  residualPermute := orderedRaw_tailPerm (x := x) A V z odd n hJ

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
