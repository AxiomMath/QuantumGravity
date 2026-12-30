import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditiveRows
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailReduction

/-! Spectator additive observables reduce the literal projected dyadic shell. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition
open private wickVertexDyadic_projectedShell_preservesRadialEvent from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailReduction
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

private theorem colour_rawRow_additive {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (m cap : ℕ) (F : ℕ → ℝ)
    {w : Space3 → ℝ} (hw : Measurable w)
    (hDisjoint : ∀ j, Disjoint
      (wickVertexHalfOpenCube ((2 : ℝ)^(l j).ring * (1 / (N : ℝ))) (l j).cell.val) {k | w k ≠ 0})
    {A : Set ℝ} (hA : MeasurableSet A) (u v : H.E) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    wickVertexCubeTranslatedForm C l S ħ m cap F u (P v) =
      wickVertexCubeTranslatedForm C l S ħ m cap F (P u) v := by
  intro P
  let e := wickVertexCubeModes C l
  have hMode (j : Fin 3) : ∀ᵐ k ∂volume, w k ≠ 0 → C.mode (l j) k = 0 :=
    ae_of_all _ fun _ hk => wickVertexCubeMode_zero_off C (l j) (fun h => disjoint_left.mp (hDisjoint j) h hk)
  have heB (i : Fin (wickVertexCubeDimension l)) : ∀ᵐ k ∂volume, w k ≠ 0 → e i k = 0 := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective l i
    simpa only [e, wickVertexCubeModes_slot] using hMode j
  unfold wickVertexCubeTranslatedForm
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun b => colour_countContact_additive_event S hħ hw e
    (fun _ => C.amplitude _) (wickVertexCubeModes_pair C l) heB cap (wickVertexCubeSlot l 1) F
    (m+1) m (C.amplitude (l 0)) (C.amplitude (l 2)) (hMode 0) (hMode 2) hA b u v

/-- An additive event commutes with the upward window operator when its weight vanishes on the enlarged annulus. -/
theorem colour_rawShell_additive_event {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {w : Space3 → ℝ} (hw : Measurable w)
    (hDisjoint : Disjoint {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} {k | w k ≠ 0})
    {A : Set ℝ} (hA : MeasurableSet A) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    U.comp P = P.comp U := by
  intro P
  let Q := (S.fock c.hbar).energy.P (Iic D)
  let τ := WickVertexShellIndex I
  let d (t : τ) (j : Fin 3) := (t.1 j).val.1
  let i (t : τ) (j : Fin 3) := (t.1 j).val.2
  let l (t : τ) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
  have hQP (z : H.E) : Q (P z) = P (Q z) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
      (sharpAdditiveObservable w hw) (measurable_fst measurableSet_Iic) hA) z
  have hContact (t : τ) (n : Fin 9 → ℕ) (m : ℕ) (u v : H.E) :
      wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u (P v) =
        wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (P u) v := by
    have hCube (j : Fin 3) : wickVertexHalfOpenCube ((2 : ℝ)^(l t n j).ring * (1 / (N : ℝ)))
        (l t n j).cell.val ⊆ {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} := by
      obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
      exact wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
        hs (d t j) (i t j) hk hk'
    unfold wickVertexDyadic_shellContact
    exact congrArg (_ * ·) (colour_rawRow_additive C (l t n) S c.quantum.ne' m cap F
      hw (fun j => hDisjoint.mono_left (hCube j)) hA u v)
  have hSelf : P.adjoint = P := ((sharpAdditiveObservable w hw).spectral S).symm _ hA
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

/-- The literal signed, Haar-projected and doubly averaged window shell
reduces every additive event whose radial weight vanishes on the enlarged annulus. -/
theorem colour_projectedShell_additive_event {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {w : Space3 → ℝ} (hw : Measurable w)
    (hZero : ∀ k : Space3, ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s) → w k = 0)
    (hRadial : ∀ k l : Space3, ‖k‖ = ‖l‖ → w k = w l)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    M.comp P = P.comp M := by
  intro P M
  let N := sharpAdditiveObservable w hw
  have hUComm : U.comp P = P.comp U :=
    colour_rawShell_additive_event C c R ρ hs hℓ I hI S cap F D U hU
      hw (disjoint_left.mpr fun k hk hne => hne (hZero k hk)) hA
  have hSelf : P.adjoint = P := (N.spectral S).symm _ hA
  have hAdj : U.adjoint.comp P = P.comp U.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp, hSelf] using
      (congrArg ContinuousLinearMap.adjoint hUComm).symm
  apply wickVertexDyadic_projectedShell_preservesRadialEvent S c.hbar wE wSq N hA ?_ (U + U.adjoint)
  · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hUComm, hAdj]
  · intro n k l h
    change (∑ i : Fin n, w (k i)) = ∑ i : Fin n, w (l i)
    exact Finset.sum_congr rfl fun i _ => hRadial _ _ (h i)

end QG.Scalar.Dynamics.Radiation
