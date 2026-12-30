import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectator
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailVacuum

/-! Later same-colour annular vacuum windows reduce the literal earlier shells. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private boundedAdd from QG.Spectral.Continuous
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

private theorem wickVertexDyadic_rawRow_spectator {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (m cap : ℕ) (F : ℕ → ℝ)
    {B : Set Space3} (hB : MeasurableSet B)
    (hDisjoint : ∀ j, Disjoint
      (wickVertexHalfOpenCube ((2 : ℝ)^(l j).ring * (1 / (N : ℝ))) (l j).cell.val) B)
    {A : Set ℝ} (hA : MeasurableSet A) (u v : H.E) :
    let P := ((relativeEntry_countBandNumber B hB).spectral S).P A
    wickVertexCubeTranslatedForm C l S ħ m cap F u (P v) =
      wickVertexCubeTranslatedForm C l S ħ m cap F (P u) v := by
  intro P
  let e := wickVertexCubeModes C l
  have hMode (j : Fin 3) : ∀ᵐ k ∂volume, k ∈ B → C.mode (l j) k = 0 :=
    ae_of_all _ fun _ hk => wickVertexCubeMode_zero_off C (l j) (fun h => disjoint_left.mp (hDisjoint j) h hk)
  have heB (i : Fin (wickVertexCubeDimension l)) : ∀ᵐ k ∂volume, k ∈ B → e i k = 0 := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective l i
    simpa only [e, wickVertexCubeModes_slot] using hMode j
  unfold wickVertexCubeTranslatedForm
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun b => relativeEntry_countContact_spectator_event S hħ hB e
    (fun _ => C.amplitude _) (wickVertexCubeModes_pair C l) heB cap (wickVertexCubeSlot l 1) F
    (m+1) m (C.amplitude (l 0)) (C.amplitude (l 2)) (hMode 0) (hMode 2) hA b u v

/-- Each spectator count event commutes with the upward window operator
when the spectator band misses the enlarged active annulus. -/
theorem wickVertexDyadic_rawShell_spectator_event {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {B : Set Space3} (hB : MeasurableSet B)
    (hDisjoint : Disjoint {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} B)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let P := ((relativeEntry_countBandNumber B hB).spectral S).P A
    U.comp P = P.comp U := by
  intro P
  let Q := (S.fock c.hbar).energy.P (Iic D)
  let τ := WickVertexShellIndex I
  let d (t : τ) (j : Fin 3) := (t.1 j).val.1
  let i (t : τ) (j : Fin 3) := (t.1 j).val.2
  let l (t : τ) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
  have hQP (w : H.E) : Q (P w) = P (Q w) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
      (relativeEntry_countBandNumber B hB) (measurable_fst measurableSet_Iic) hA) w
  have hContact (t : τ) (n : Fin 9 → ℕ) (m : ℕ) (u v : H.E) :
      wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u (P v) =
        wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (P u) v := by
    have hCube (j : Fin 3) : wickVertexHalfOpenCube ((2 : ℝ)^(l t n j).ring * (1 / (N : ℝ)))
        (l t n j).cell.val ⊆ {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} := by
      obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
      exact wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
        hs (d t j) (i t j) hk hk'
    unfold wickVertexDyadic_shellContact
    exact congrArg (_ * ·) (wickVertexDyadic_rawRow_spectator C (l t n) S c.quantum.ne' m cap F
      hB (fun j => hDisjoint.mono_left (hCube j)) hA u v)
  have hSelf : P.adjoint = P := ((relativeEntry_countBandNumber B hB).spectral S).symm _ hA
  ext v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, U (P v)⟫_ℂ = ⟪u, P (U v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left P (U v) u, hSelf, hU, hU]
  unfold wickVertexDyadic_windowForm
  change (∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q u) (Q (P v))) =
    ∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q (P u)) (Q v)
  rw [hQP u, hQP v]
  exact Finset.sum_congr rfl fun t _ => tsum_congr fun n => tsum_congr fun m =>
    hContact t n m (Q u) (Q v)

private theorem wickVertexDyadic_projectedShell_preservesRadialEvent {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) (N : ShellObservable ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (hRadial : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) → N.value n k = N.value n l)
    (T : Op H) :
    let P := (N.spectral S).P A
    let M := wickVertexDyadic_projectedShell S ħ wE wSq T
    T.comp P = P.comp T → M.comp P = P.comp M := by
  intro P M hT
  let E := N.spectral S
  let Q := E.P Aᶜ
  have hEmpty : E.P ∅ = 0 := by
    ext v
    exact (lawZero E MeasurableSet.empty v).mp measure_empty
  have hPQ : P.comp Q = 0 := by
    change E.P A * E.P Aᶜ = 0
    rw [← E.inter _ _ hA hA.compl, inter_compl_self, hEmpty]
  have hQP : Q.comp P = 0 := by
    change E.P Aᶜ * E.P A = 0
    rw [← E.inter _ _ hA.compl hA, compl_inter_self, hEmpty]
  have hInd : ind A + ind Aᶜ = (1 : ℝ → ℂ) := by
    ext x
    by_cases hx : x ∈ A <;> simp [ind, hx]
  have hSum : P + Q = ContinuousLinearMap.id ℂ H.E := by
    ext v
    change E.P A v + E.P Aᶜ v = v
    rw [← boundedInd E hA, ← boundedInd E hA.compl, ← boundedAdd E (indBB hA) (indBB hA.compl),
      hInd, boundedOne]
  have hRad (K : Set ℝ) (n : ℕ) (k l : Shell n) (h : ∀ i, ‖k i‖ = ‖l i‖) :
      N.value n k ∈ K ↔ N.value n l ∈ K := by rw [hRadial n k l h]
  have hLeft : P.comp (M.comp Q) = 0 :=
    wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq N N hA hA.compl (hRad A) (hRad Aᶜ) T
      (by change P.comp (T.comp Q) = 0
          rw [← ContinuousLinearMap.comp_assoc, ← hT, ContinuousLinearMap.comp_assoc, hPQ,
            ContinuousLinearMap.comp_zero])
  have hRight : Q.comp (M.comp P) = 0 :=
    wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq N N hA.compl hA (hRad Aᶜ) (hRad A) T
      (by change Q.comp (T.comp P) = 0
          rw [hT, ← ContinuousLinearMap.comp_assoc, hQP, ContinuousLinearMap.zero_comp])
  calc
    M.comp P = (P + Q).comp (M.comp P) := by rw [hSum, ContinuousLinearMap.id_comp]
    _ = P.comp (M.comp P) := by rw [ContinuousLinearMap.add_comp, hRight, add_zero]
    _ = P.comp (M.comp (P + Q)) := by rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
      hLeft, add_zero]
    _ = P.comp M := by rw [hSum, ContinuousLinearMap.comp_id]

/-- The literal signed, Haar-projected and doubly averaged window shell
reduces every sharp spectator count event of a disjoint radial band. -/
theorem wickVertexDyadic_projectedShell_spectator_event {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hDisjoint : Disjoint {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} {k : Space3 | ‖k‖ ∈ B})
    {A : Set ℝ} (hA : MeasurableSet A) :
    let b := {k : Space3 | ‖k‖ ∈ B}
    let P := ((relativeEntry_countBandNumber b (hB.preimage continuous_norm.measurable)).spectral S).P A
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    M.comp P = P.comp M := by
  intro b P M
  let N := relativeEntry_countBandNumber b (hB.preimage continuous_norm.measurable)
  have hUComm : U.comp P = P.comp U :=
    wickVertexDyadic_rawShell_spectator_event C c R ρ hs hℓ I hI S cap F D U hU
      (hB.preimage continuous_norm.measurable) hDisjoint hA
  have hSelf : P.adjoint = P := (N.spectral S).symm _ hA
  have hAdj : U.adjoint.comp P = P.comp U.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp, hSelf] using
      (congrArg ContinuousLinearMap.adjoint hUComm).symm
  apply wickVertexDyadic_projectedShell_preservesRadialEvent S c.hbar wE wSq N hA ?_ (U + U.adjoint)
  · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hUComm, hAdj]
  · intro n k l h
    change (∑ i : Fin n, if ‖k i‖ ∈ B then (1 : ℝ) else 0) =
      ∑ i : Fin n, if ‖l i‖ ∈ B then (1 : ℝ) else 0
    simp only [h]

/-- The later-block vacuum of a colour reduces each literal projected
dyadic shell from an earlier block of that same colour. The assertion
holds on the entire Fock space, for every energy window and profile
represented by the stated upward form. -/
theorem wickVertexDyadic_projectedShell_colourTailVacuum {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1+(2 : ℝ)^(d+n)))
    {colour M n : ℕ} (hEarlier : Nat.sqrt (d+n) < M) (hColour : Nat.sqrt (d+n) % 2 = colour)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell ((2 : ℝ)^(d+n))
      (wickVertexDyadicStageLength (J n)))
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ ((2 : ℝ)^(d+n))
      (wickVertexDyadicStageLength (J n)) I S cap F D u v) :
    let P := wickVertexDyadic_colourTailVacuum S d J colour M
    let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    T.comp P = P.comp T := by
  intro P T
  have hLength : 1 ≤ wickVertexDyadicStageLength (J n) := by
    unfold wickVertexDyadicStageLength
    have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ n).1])
    linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log (J n) by linarith)]
  apply wickVertexDyadic_projectedShell_spectator_event C c R ρ (by positivity) hLength I hI
    S cap F D wE wSq U hU (wickVertexDyadic_colourTailRadii_measurable d J colour M)
    ?_ measurableSet_Iio
  rw [disjoint_left]
  intro k hk hTail
  have hTail' : ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J colour M := hTail
  obtain ⟨n', hn'⟩ := mem_iUnion.mp hTail'
  split at hn'
  · rename_i hLater
    have hBlocks := hEarlier.trans_le hLater.1
    exact disjoint_left.mp (wickVertexDyadic_sameColourBlocks_disjoint hd J hJ
      hBlocks.ne (hColour.trans hLater.2.symm)) ⟨n, rfl, hk⟩ ⟨n', rfl, hn'⟩
  · exact hn'.elim

end QG.Scalar.Fields
