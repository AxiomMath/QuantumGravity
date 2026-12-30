import QG.Scalar.Laboratory.Communication.Offers.PilotEvolution
import QG.Scalar.Laboratory.Dials.LabCircleOffset
import QG.Scalar.Laboratory.Controls.LabTerminalLocality
import QG.Scalar.Laboratory.Communication.Offers.StageParity

/-! Compare the moved gate column with the bounded circle trajectory. -/

noncomputable section

open Set
open scoped Classical Topology ComplexConjugate InnerProductSpace NNReal
namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.Timing Recognition
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private zeroOccupation_closed from QG.Scalar.Laboratory.Communication.Offers.GateSpectator
open private keep keep_eq clear_eq occupation_eq_of_keep_clear from QG.Scalar.Laboratory.Controls.LabTerminalLocality
open private clear from QG.Scalar.Laboratory.Controls.LabOpeningLocality
open private labExchange_local labExchange_spectator labPropagate_local
  from QG.Scalar.Laboratory.Controls.LabOccupationGate
open private pointerWord pointerCoefficient pointerWord_local pointerWord_spectator
  pointerCoefficient_congr pointer_sum from QG.Scalar.Laboratory.Controls.LabPointer

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}

def pilotShiftAt (A : OscFrame w ι) (s : Finset ι) (y : Means ι) (u : ℝ) :
    Unitary x.H x.H := x.F.D (pilotMomentumLabel A s (fun i => -y i u))

theorem pilotShiftAt_eq_dated (A : OscFrame w ι) (s : Finset ι) (y : Means ι) (t : ℝ)
    (hY : ∀ i ∉ s, y i t = 0) : pilotShiftAt A s y t = x.F.D (datedPilotLabel A y t) := by
  have h : pilotMomentumLabel A s (fun i => -y i t) = datedPilotLabel A y t := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    change (-y i t) • A.p i = 0
    rw [hY i hi, neg_zero, zero_smul]
  exact congrArg x.F.D h

private theorem pilot_gate_local_sum {κ : Type} [Fintype κ]
    (D : Ordinary A) (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (s : Finset ι) (y : Means ι) (t : ℝ) (F : Op x.H)
    (word : κ → (ι → ℕ) → ι → ℕ) (coef : κ → (ι → ℕ) → ℂ)
    (hF : ∀ a v, F (D.V a v) = ∑ k, coef k a • D.V (word k a) v)
    (hFixed : ∀ k a i, i ∈ s → word k a i = a i)
    (hLocal : ∀ k a b, (∀ i ∉ s, a i = b i) → ∀ i ∉ s, word k a i = word k b i)
    (hCoef : ∀ k a b, (∀ i ∉ s, a i = b i) → coef k a = coef k b) :
    Commute F (unitaryOp (pilotShiftAt A s y t)) := by
  let I := sᶜ
  let U := pilotShiftAt A s y t
  let B := carry J (unitaryOp U)
  obtain ⟨R, hR⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  have hLine (i : ι) (hi : i ∈ I) (r : ℝ) :
      Commute B (unitaryOp (w.W (r • A.q i))) ∧ Commute B (unitaryOp (w.W (r • A.p i))) := by
    have his : i ∉ s := Finset.mem_compl.mp hi
    constructor <;> apply ContinuousLinearMap.ext <;> intro z <;> obtain ⟨v, rfl⟩ := J.surjective z
    · change B (w.W (r • A.q i) (J v)) = w.W (r • A.q i) (B (J v))
      rw [(hJ i r v).1, carryAt, carryAt]
      change J (U (x.F.D (r • A.q i) v)) = w.W (r • A.q i) (J (U v))
      rw [(hJ i r (U v)).1]
      exact congrArg J (pilotMomentum_lines A s (fun i => -y i t) i his r v).1.symm
    · change B (w.W (r • A.p i) (J v)) = w.W (r • A.p i) (B (J v))
      rw [(hJ i r v).2, carryAt, carryAt]
      change J (U (x.F.D (r • A.p i) v)) = w.W (r • A.p i) (J (U v))
      rw [(hJ i r (U v)).2]
      exact congrArg J (pilotMomentum_lines A s (fun i => -y i t) i his r v).2.symm
  let f (a b : ι → ℕ) : ℂ := ∑ k, if a = keep I (word k b) then coef k b else 0
  have hMatrix := QG.Scalar.Laboratory.labAddressedMatrix_commutes A (carry J F) B I
    (fun i hi => ⟨fun r => (hLine i hi r).1, fun r => (hLine i hi r).2⟩) f
  have hSparse (n m : ι → ℕ) (u v : A.rem.E) :
      ⟪A.V n u, carry J F (A.V m v)⟫_ℂ =
        (∑ k, if n = word k m then coef k m else 0) * ⟪u,v⟫_ℂ := by
    obtain ⟨z, rfl⟩ := R.surjective v
    rw [← hR, carryAt, hF, map_sum, inner_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, hR, inner_smul_right]
    by_cases hn : n = word k m
    · simp only [hn, ite_true, LinearIsometry.inner_map_map]
    · rw [ite_eq_right hn, zero_mul, A.orthogonal n (word k m) hn u (R z), mul_zero]
  have hLoc (m : ι → ℕ) (i : ι) (hi : i ∉ s) : m i = keep I m i := by
    simp [keep, I, hi]
  have hPhys : Commute (carry J F) B := by
    apply hMatrix
    intro n m u v
    rw [hSparse]
    by_cases h : ∀ i ∉ I, n i = m i
    · rw [ite_eq_left h]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hb : ∀ i ∉ I, n i = word k m i := fun i hi =>
        (h i hi).trans (hFixed k m i (by simpa only [I, Finset.mem_compl, not_not] using hi)).symm
      have hk : keep I (word k m) = keep I (word k (keep I m)) :=
        keep_eq.mpr fun i hi => hLocal k m (keep I m) (hLoc m) i (Finset.mem_compl.mp hi)
      have he : n = word k m ↔ keep I n = keep I (word k (keep I m)) := by
        rw [← hk]
        exact ⟨congrArg (keep I), fun hh => occupation_eq_of_keep_clear hh (clear_eq.mpr hb)⟩
      exact if_congr he (hCoef k m (keep I m) (hLoc m)) rfl
    · rw [ite_eq_right h]
      have hZero (k : κ) : n ≠ word k m := fun he => h (fun i hi => by
        rw [he, hFixed k m i (by simpa only [I, Finset.mem_compl, not_not] using hi)])
      simp [hZero]
  apply ContinuousLinearMap.ext
  intro z
  apply J.injective
  have he := DFunLike.congr_fun hPhys.eq (J z)
  change carry J F (B (J z)) = B (carry J F (J z)) at he
  change J (F (unitaryOp U z)) = J (unitaryOp U (F z))
  simpa only [B, carryAt] using he

omit [Fintype ι] in
private theorem gate_local_extend (s : Finset ι) (T : Set ι) (F : (ι → ℕ) → ι → ℕ)
    (hT : ∀ i ∈ T, i ∉ s)
    (hFixed : ∀ a i, i ∉ T → F a i = a i)
    (hLocal : ∀ a b, EqOn a b T → EqOn (F a) (F b) T) :
    (∀ a i, i ∈ s → F a i = a i) ∧
      ∀ a b, (∀ i ∉ s, a i = b i) → ∀ i ∉ s, F a i = F b i := by
  refine ⟨fun a i hi => hFixed a i (fun h => hT i h hi), ?_⟩
  intro a b h i hi
  by_cases hIt : i ∈ T
  · exact hLocal a b (fun j hj => h j (hT j hj)) hIt
  · rw [hFixed a i hIt, hFixed b i hIt, h i hi]

/-- Each frozen gate commutes with the simultaneous pilot displacement
when its actual addresses are disjoint from the pilot addresses. -/
theorem pilotShift_does_commute (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (s : Finset ι) (y : Means ι) (t : ℝ)
    {m : Step ι} {U : Unitary x.H x.H} (hU : Canonical.Timing.does D U m)
    (hSlot : ∀ i ∈ s, i ∉ gateSlots m) :
    Commute (unitaryOp U) (unitaryOp (pilotShiftAt A s y t)) := by
  have hSingle (V : Unitary x.H x.H) (F : (ι → ℕ) → ι → ℕ)
      (hV : ∀ a v, V (D.V a v) = D.V (F a) v)
      (hFixed : ∀ a i, i ∈ s → F a i = a i)
      (hLocal : ∀ a b, (∀ i ∉ s, a i = b i) → ∀ i ∉ s, F a i = F b i) :
      Commute (unitaryOp V) (unitaryOp (pilotShiftAt A s y t)) :=
    pilot_gate_local_sum D J hJ s y t _ (κ := Unit) (fun _ => F) (fun _ _ => 1)
      (fun a v => by simpa only [unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, Fintype.sum_unique, one_smul] using hV a v)
      (fun _ => hFixed) (fun _ => hLocal) (fun _ _ _ _ => rfl)
  cases m with
  | transfer I J' =>
    let F (j : Bool) := exchangeOne (I j) (J' j)
    have hx (j : Bool) := gate_local_extend s (range (I j) ∪ range (J' j)) (F j)
      (fun i hi hs => hSlot i hs (mem_iUnion.mpr ⟨j, hi⟩))
      (fun a _ hi => labExchange_spectator (I j) (J' j) a hi) (labExchange_local (I j) (J' j))
    exact hSingle U (F true ∘ F false) hU
      (fun a i hi => (hx true).1 (F false a) i hi |>.trans ((hx false).1 a i hi))
      (fun a b h => (hx true).2 _ _ ((hx false).2 a b h))
  | copy J' =>
    let F (j : Bool) := propagate (J' false j) (J' true j)
    have hx (j : Bool) := gate_local_extend s (range (J' false j) ∪ range (J' true j)) (F j)
      (fun i hi hs => hSlot i hs (mem_iUnion.mpr ⟨j, hi⟩))
      (fun a _ hi => propagate_spectator (a := a) _ (fun h => hi (mem_union_right _ h)))
      (labPropagate_local (J' false j) (J' true j))
    exact hSingle U (F true ∘ F false) hU
      (fun a i hi => (hx true).1 (F false a) i hi |>.trans ((hx false).1 a i hi))
      (fun a b h => (hx true).2 _ _ ((hx false).2 a b h))
  | detect b I J' =>
    obtain ⟨V, rfl, hV⟩ := hU
    have each (j : Bool) : Commute (unitaryOp (V j)) (unitaryOp (pilotShiftAt A s y t)) := by
      let T := range (I j) ∪ range (J' false j)
      have hT (i : ι) (hi : i ∈ T) : i ∉ s := fun hs => hSlot i hs (mem_iUnion.mpr ⟨j, hi⟩)
      have hWords (k : Fin 4 × Fin 4) := gate_local_extend s T (pointerWord (I j) (J' false j) k)
        hT (pointerWord_spectator (I j) (J' false j) k) (pointerWord_local (I j) (J' false j) k)
      apply pilot_gate_local_sum D J hJ s y t _ (pointerWord (I j) (J' false j))
        (fun k a => pointerCoefficient (b j) (I j) a k)
      · intro a v
        change V j (D.V a v) = _
        rw [hV j a v, pointer_sum]
      · exact fun k => (hWords k).1
      · exact fun k => (hWords k).2
      · intro k a d h
        exact pointerCoefficient_congr (fun e => h _ (hT _ (mem_union_left _ ⟨e, rfl⟩)))
    change Commute (unitaryOp (V true) * unitaryOp (V false)) _
    exact (each true).mul_left (each false)

private theorem pilotShift_circle_commute (C : Canonical.Timing.Circle D S ε y g slots)
    (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ j : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get j))
    (s : Finset ι) (hSlots : ∀ j : Fin g.length, ∀ i ∈ s, i ∉ gateSlots (g.get j))
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (u : ℝ) (z : x.H.E) :
    pilotShiftAt A s y u ((∑ j, C.rate j u • C.K j) z) =
      (∑ j, C.rate j u • C.K j) (pilotShiftAt A s y u z) := by
  let P := pilotShiftAt A s y u
  have hEach (j : Fin g.length) : Commute (C.K j) (unitaryOp P) := by
    obtain ⟨U, _, hU, hK⟩ := StageParity.drive_generator D S (g.get j) (hSep j)
    rw [(hUse j).1, hK]
    exact ((Commute.one_left _).sub_left (pilotShift_does_commute D J hJ s y u hU (hSlots j))).smul_left _
  simp only [sum_apply, smul_apply, ← Complex.coe_smul, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun v : x.H.E => ((C.rate j u : ℝ) : ℂ) • v)
    (DFunLike.congr_fun (hEach j).eq z).symm

private theorem project_commute_of_selfAdjoint {H : Hilbert} (P : Submodule ℂ H.E)
    [P.HasOrthogonalProjection] (K : Op H) (hK : IsSelfAdjoint K)
    (hP : MapsTo K P P) (z : H.E) : P.starProjection (K z) = K (P.starProjection z) := by
  have hAdj : K.adjoint = K := hK.star_eq
  have hPerp : MapsTo K Pᗮ Pᗮ := by
    apply ContinuousLinearMap.orthogonal_mem_invtSubmodule (T := K) (U := P)
    rw [hAdj]
    exact hP
  apply P.eq_starProjection_of_mem_orthogonal (hP (P.starProjection_apply_mem z))
  rw [← map_sub]
  exact hPerp (P.sub_starProjection_mem_orthogonal z)

/-- The gate-only part of the same signed circle preserves all addressed
pilot reset occupations through the entire gate path. -/
theorem exists_pilotGate_path (C : Canonical.Timing.Circle D S ε y g slots)
    (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ j : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get j))
    (s : Finset ι) (hSlots : ∀ j : Fin g.length, ∀ i ∈ s, i ∉ gateSlots (g.get j)) (r : ℝ) :
    ∃ G : ℝ → Unitary x.H x.H, (∀ v, G r v = v) ∧
      (∀ u v, HasDerivAt (fun t => G t v) ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u v)) u) ∧
      ∀ i ∈ s, ∀ u, MapsTo (G u) (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i) := by
  let K (t : ℝ) : Op x.H := ∑ j, C.rate j t • C.K j
  let B (t : ℝ) : Op x.H := (-Complex.I) • K t
  have hSelf (t : ℝ) : IsSelfAdjoint (K t) := by
    unfold IsSelfAdjoint K
    simp only [star_sum, star_smul, star_trivial, fun j => (C.gates j).1.star_eq]
  have hSkew (t : ℝ) : (B t).adjoint = -B t := by
    change star ((-Complex.I) • K t) = -((-Complex.I) • K t)
    simp [star_smul, Complex.conj_I, (hSelf t).star_eq]
  have hContK : Continuous K := by
    apply continuous_finsetSum
    intro j _
    exact ((C.smooth j).1 0).continuous.smul continuous_const
  have hContB : Continuous B := (continuous_const (y := (-Complex.I : ℂ))).smul hContK
  have hContCol (z : x.H.E) : Continuous (fun t => B t z) :=
    ((ContinuousLinearMap.apply ℂ x.H.E z).continuous.comp hContB)
  have hBound (a b : ℝ) : ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖B t‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hContB.continuousOn
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun t ht => (hM t ht).trans (le_max_left _ _)⟩
  obtain ⟨G, hInit, hG⟩ := Fields.exists_strongUnitaryEvolution B hSkew hContCol hBound r
  refine ⟨G, hInit, hG, ?_⟩
  intro i hi t v hv
  let P := zeroOccupation D.toColumns i
  let : CompleteSpace P := (zeroOccupation_closed D.toColumns i).completeSpace_coe
  have hGate (j : Fin g.length) : MapsTo (C.K j) P P := by
    obtain ⟨U, _, hU, hK⟩ := StageParity.drive_generator D S (g.get j) (hSep j)
    intro z hz
    rw [(hUse j).1, hK]
    change (Real.pi / 2) • (z - U z) ∈ P
    rw [← Complex.coe_smul]
    exact P.smul_mem _ (P.sub_mem hz (zeroOccupation_does D (hSlots j i hi) hU hz))
  have hK (u : ℝ) : MapsTo (K u) P P := by
    intro z hz
    simp only [K, sum_apply, smul_apply, ← Complex.coe_smul]
    exact P.sum_mem fun j _ => P.smul_mem _ (hGate j hz)
  have hP (u : ℝ) (z : x.H.E) : P.starProjection (B u z) = B u (P.starProjection z) := by
    change P.starProjection ((-Complex.I) • K u z) = (-Complex.I) • K u (P.starProjection z)
    rw [map_smul, project_commute_of_selfAdjoint P _ (hSelf u) (hK u)]
  have hProjected (u : ℝ) : HasDerivAt (fun t => P.starProjection (G t v))
      (B u (P.starProjection (G u v))) u := by
    rw [← hP]
    exact (P.starProjection.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hG u v)
  have he := skewODE_unique hSkew hProjected (fun u => hG u v)
    (by rw [hInit, P.starProjection_eq_self_iff]; exact hv)
  exact P.starProjection_eq_self_iff.mp (congrFun he t)

/-- The moved column has a strong derivative with an error controlled by
the clipping radius and the sum of the actual pilot rates. -/
theorem pilotGate_derivative_residual (C : Canonical.Timing.Circle D S ε y g slots)
    (s : Finset ι) {M : ℝ} (hM : 0 < M) (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (G : ℝ → Unitary x.H x.H) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 4)
    (v : x.H.E)
    (hY : ∀ i ∈ s, HasDerivAt (y i) (deriv (y i) u) u)
    (hOff : ∀ i ∉ s, deriv (y i) u = 0)
    (hReset : ∀ i ∈ s, G u v ∈ zeroOccupation D.toColumns i)
    (hG : HasDerivAt (fun t => G t v)
      ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u v)) u)
    (hComm : ∀ z, pilotShiftAt A s y u ((∑ j, C.rate j u • C.K j) z) =
      (∑ j, C.rate j u • C.K j) (pilotShiftAt A s y u z)) :
    let V := fun t => pilotShiftAt A s y t (G t v)
    ∃ b, HasDerivAt V b u ∧
      ‖b - (-Complex.I) • C.B u (V u)‖ ≤ ((∑ i ∈ s, |deriv (y i) u|) * (3/M)) * ‖v‖ := by
  intro V
  let W := pilotShiftAt A s y
  let K : Op x.H := ∑ j, C.rate j u • C.K j
  let P (i : ι) := (w.freeΦ (A.p i)).bounded (fun p => (QG.Scalar.Laboratory.labMomentumClip M p : ℂ))
  have hGraphs (i : ι) (hi : i ∈ s) :=
    zeroOccupation_momentum_graphs D i (hReset i hi)
  have hExists (i : ι) : ∃ b, i ∈ s → Graph (w.freeΦ (A.p i)).operator (G u v) b := by
    by_cases hi : i ∈ s
    · obtain ⟨b, _, hb, _, _⟩ := hGraphs i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using hExists
  let z := ∑ i ∈ s, deriv (y i) u • W u (b i)
  let zClip := ∑ i ∈ s, deriv (y i) u • P i (V u)
  have hShift := pilotMomentum_hasDerivAt A s (fun i t => -y i t) u
    (fun i => -deriv (y i) u) (fun i hi => (hY i hi).neg) b hb
  have hShift' : HasDerivAt (fun t => W t (G u v)) ((-Complex.I) • z) u := by
    apply hShift.congr_deriv
    change Complex.I • W u (∑ i ∈ s, -deriv (y i) u • b i) = (-Complex.I) • z
    have hMap (i : ι) : W u (deriv (y i) u • b i) = deriv (y i) u • W u (b i) := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    simp only [z, neg_smul, Finset.sum_neg_distrib, map_neg, map_sum, hMap, smul_neg]
  have hWC (z : x.H.E) : ContinuousAt (fun t => W t z) u :=
    pilotMomentum_continuousAt A s _ u (fun i hi => (hY i hi).neg.continuousAt) z
  have hV : HasDerivAt V ((-Complex.I) • (K (V u) + z)) u := by
    have h := moving_action_derivative W hWC hG hShift'
    simpa only [V, W, map_smul, ← smul_add, hComm, add_comm z] using h
  have hStep : C.B u (V u) = K (V u) + zClip := by
    rw [C.step u hu, hCutoff, add_apply]
    congr 1
    rw [sum_apply]
    simp only [smul_apply, P, zClip]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hOff i hi, zero_smul]).symm
  have hClip (i : ι) (hi : i ∈ s) : ‖W u (b i) - P i (V u)‖ ≤ (3/M) * ‖v‖ := by
    obtain ⟨d, hd, hBound⟩ := pilotMomentum_clip_error D s (fun j => -y j u) i hM (hReset i hi)
    have hMap := pilotMomentum_graph_map A s (fun j => -y j u) i (hb i hi)
    rw [← Spectral.graphUnique hMap hd] at hBound
    simpa only [W, P, V, pilotShiftAt, (G u).norm_map] using hBound
  refine ⟨_, hV, ?_⟩
  rw [hStep, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, add_sub_add_left_eq_sub]
  simp only [z, zClip, ← Finset.sum_sub_distrib, ← smul_sub]
  calc
    _ ≤ ∑ i ∈ s, ‖deriv (y i) u • (W u (b i) - P i (V u))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, |deriv (y i) u| * ((3/M) * ‖v‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hClip i hi) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The centered bounded circle trajectory and a moved gate column agree
up to a clipping error on every subinterval of the active span. -/
theorem pilotGate_centered_compare (C : Canonical.Timing.Circle D S ε y g slots) (T : Trajectory C)
    (s : Finset ι) {M R : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M) (G : ℝ → Unitary x.H x.H)
    {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 4) (hb : b ∈ Icc (-1 : ℝ) 4) (v : x.H.E)
    (hY : ∀ u i, u ∈ uIcc a b → i ∈ s → HasDerivAt (y i) (deriv (y i) u) u)
    (hOff : ∀ u i, u ∈ uIcc a b → i ∉ s → deriv (y i) u = 0)
    (hReset : ∀ u i, u ∈ uIcc a b → i ∈ s → G u v ∈ zeroOccupation D.toColumns i)
    (hG : ∀ u ∈ uIcc a b, HasDerivAt (fun t => G t v)
      ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u v)) u)
    (hComm : ∀ u ∈ uIcc a b, ∀ z,
      pilotShiftAt A s y u ((∑ j, C.rate j u • C.K j) z) =
      (∑ j, C.rate j u • C.K j) (pilotShiftAt A s y u z))
    (hRate : ∀ u ∈ uIcc a b, ∑ i ∈ s, |deriv (y i) u| ≤ R) :
    let V := fun t => pilotShiftAt A s y t (G t v)
    ‖V b - T.U 0 (S*b) ((T.U 0 (S*a)).symm (V a))‖ ≤
      (R * (3/M) * ‖v‖) * |b-a| := by
  intro V
  let U (u : ℝ) := T.U 0 (S*u)
  let path (u : ℝ) := (U u).symm (V u)
  have hZ : |(0 : ℝ)| ≤ C.Δ := by simpa only [abs_zero] using C.narrow.1.le
  have hSub : uIcc a b ⊆ Icc (-1 : ℝ) 4 := uIcc_subset_Icc ha hb
  have hU (u : ℝ) (hu : u ∈ uIcc a b) (z : x.H.E) :
      HasDerivAt (fun t => U t z) ((-Complex.I) • C.B u (U u z)) u := by
    have hDate : S*u ∈ Icc (-S) (4*S) := by
      have hx := hSub hu
      constructor
      · simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hx.1 hS.le
      · rw [mul_comm 4]
        exact mul_le_mul_of_nonneg_left hx.2 hS.le
    have h := (T.derivative 0 hZ (S*u) hDate z).scomp u ((hasDerivAt_id u).const_mul S)
    simpa only [U, Function.comp_def, id_eq, mul_one, mul_div_cancel_left₀ _ hS.ne', add_zero,
      ← Complex.coe_smul, smul_smul, mul_comm (S : ℂ),
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hS.ne')] using h
  let L := R * (3/M) * ‖v‖
  have hD (u : ℝ) (hu : u ∈ uIcc a b) :
      DifferentiableAt ℝ path u ∧ ‖deriv path u‖ ≤ L := by
    obtain ⟨d, hd, hNorm⟩ :=
      pilotGate_derivative_residual C s hM hCutoff G u (hSub hu) v
        (fun i => hY u i hu) (fun i => hOff u i hu) (fun i => hReset u i hu) (hG u hu) (hComm u hu)
    have hp : HasDerivAt path ((U u).symm (d - (-Complex.I) • C.B u (V u))) u := by
      apply Fields.inverse_unitary_column_deriv (fun z => (hU u hu z).continuousAt) _ hd
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hU u hu ((U u).symm (V u))
    refine ⟨hp.differentiableAt, ?_⟩
    rw [hp.deriv, LinearIsometryEquiv.norm_map]
    exact hNorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hRate u hu) (by positivity)) (norm_nonneg _))
  have hSpan (l r : ℝ) (h : l ≤ r) (hIncl : Icc l r ⊆ uIcc a b) :
      ‖path r - path l‖ ≤ L * (r-l) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hD u (hIncl hu)).1.hasDerivAt.hasDerivWithinAt)
      (fun u hu => (hD u (hIncl (Ico_subset_Icc_self hu))).2) r ⟨h, le_rfl⟩
  have hBound : ‖path b - path a‖ ≤ L * |b-a| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hSpan a b hab (by rw [uIcc_of_le hab])
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
      exact hSpan b a hba (by rw [uIcc_of_ge hba])
  rw [← (U b).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
  exact hBound

/-- One gate path from the restart date compares the signed circle on
every reset column, every active date and every permitted pulse offset. -/
theorem pilotGate_signed_compare (C : Canonical.Timing.Circle D S ε y g slots) (T : Trajectory C)
    (s : Finset ι) {M R : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ j : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get j))
    (hSlots : ∀ j : Fin g.length, ∀ i ∈ s, i ∉ gateSlots (g.get j))
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 4)
    (hY : ∀ u i, u ∈ Icc (-1 : ℝ) 4 → i ∈ s → HasDerivAt (y i) (deriv (y i) u) u)
    (hOff : ∀ u i, u ∈ Icc (-1 : ℝ) 4 → i ∉ s → deriv (y i) u = 0)
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ s, |deriv (y i) u| ≤ R) :
    ∃ G : ℝ → Unitary x.H x.H, (∀ z, G a z = z) ∧
      (∀ u z, HasDerivAt (fun t => G t z) ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u z)) u) ∧
      ∀ b ∈ Icc (-1 : ℝ) 4, ∀ v : x.H.E, (∀ i ∈ s, v ∈ zeroOccupation D.toColumns i) →
        ∀ θ, |θ| ≤ C.Δ →
        ‖pilotShiftAt A s y b (G b v) -
          T.U θ (S*b) ((T.U θ (S*a)).symm (pilotShiftAt A s y a v))‖ ≤
            ((R * (3/M)) * |b-a| + ε) * ‖v‖ := by
  obtain ⟨G, hInit, hG, hReset⟩ := exists_pilotGate_path C hUse hSep s hSlots a
  refine ⟨G, hInit, hG, fun b hb v hv θ hθ => ?_⟩
  have hSpan : uIcc a b ⊆ Icc (-1 : ℝ) 4 := uIcc_subset_Icc ha hb
  let z := pilotShiftAt A s y a v
  let W := pilotShiftAt A s y b (G b v)
  let V (θ : ℝ) := T.U θ (S*b) ((T.U θ (S*a)).symm z)
  have hCentered : ‖W - V 0‖ ≤ (R * (3/M) * ‖v‖) * |b-a| := by
    simpa only [hInit, W, V, z] using
      (pilotGate_centered_compare C T s hM hS hCutoff G ha hb v
        (fun u i hu => hY u i (hSpan hu)) (fun u i hu => hOff u i (hSpan hu))
        (fun u i _ hi => hReset i hi u (hv i hi)) (fun u _ => hG u v)
        (fun u _ => pilotShift_circle_commute C hUse hSep s hSlots J hJ u)
        (fun u hu => hRate u (hSpan hu)))
  have hDate (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 4) : S*u ∈ Icc (-S) (4*S) := by
    constructor
    · simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hu.1 hS.le
    · rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left hu.2 hS.le
  have hOffset : ‖V 0 - V θ‖ ≤ ε * ‖v‖ := by
    rw [norm_sub_rev]
    simpa only [V, z, LinearIsometryEquiv.norm_map] using
      (QG.Scalar.Laboratory.labCircle_offset_evolution T hS hθ (hDate a ha) (hDate b hb) z)
  calc
    ‖W - V θ‖ ≤ ‖W - V 0‖ + ‖V 0 - V θ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (R * (3/M) * ‖v‖) * |b-a| + ε * ‖v‖ := add_le_add hCentered hOffset
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
