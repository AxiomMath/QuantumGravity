import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar

/-! The scalar daughter splits in the presence of the original tensor spectator. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private splitToTriple tripleSplit_preserving pairSpinLp pairSpinLp_ae ae_symmetrize_congr
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalTensorPair_qmp
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private physicalMixedCoefficient_screen from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening

variable {H : Hilbert}

private theorem physicalMixedSwap_preserving : MeasurePreserving Prod.swap
    (incidentMeasure (volume : Measure Space3)) (incidentMeasure (volume : Measure Space3)) :=
  Measure.measurePreserving_swap

private def physicalMixedSpectatorCoord (S : Sectors H) (i j : Axis) :
    H.E →L[ℂ] Lp ℂ 2 (incidentMeasure (volume : Measure Space3)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap physicalMixedSwap_preserving).toContinuousLinearMap.comp
    (pairSpinLp S i j)

private theorem physicalMixedSpectatorCoord_ae (S : Sectors H) (i j : Axis) (v : H.E) :
    physicalMixedSpectatorCoord S i j v =ᵐ[incidentMeasure (volume : Measure Space3)]
      fun z => S.wave 2 v ![z.2,z.1] ![tt i j,sc] :=
  (Lp.coeFn_compMeasurePreserving (pairSpinLp S i j v) physicalMixedSwap_preserving).trans
    (physicalMixedSwap_preserving.quasiMeasurePreserving.ae_eq_comp (pairSpinLp_ae S i j v))

private def physicalMixedDaughterFamily (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (s : Spins 3) : H.E →L[ℂ] SpinWave 3 :=
  match s 0, s 1, s 2 with
  | .inl (l,m), .inr _, .inl (i,j) =>
    (2 * Real.sqrt 3 : ℂ) • splitToTriple.toContinuousLinearMap.comp
      ((rareReturn_gapMixedBlock volume c cut D n l m).comp (physicalMixedSpectatorCoord S i j))
  | _, _, _ => 0

def rareReturn_ordered_physicalMixedDaughterShell (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) : Op H :=
  rareReturn_ordered_physicalLift S (physicalMixedDaughterFamily S c cut D n)

private def physicalMixedDaughterRow (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) : ℂ :=
  match s 0, s 1, s 2 with
  | .inl (l,m), .inr _, .inl (i,j) =>
    (2 * Real.sqrt 3 : ℂ) * (rareReturn_gapMixedCoefficient c cut D n l m (k 0,k 1) *
      S.wave 2 v ![k 2,k 0+k 1] ![tt i j,sc])
  | _, _, _ => 0

private theorem physicalMixedDaughterFamily_ae (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    (fun k s => physicalMixedDaughterFamily S c cut D n s v k) =ᵐ[volume]
      physicalMixedDaughterRow S c cut D n v := by
  refine (ae_all_iff.mpr fun s : Spins 3 => ?_).mono fun _ hk => funext hk
  change (fun k => physicalMixedDaughterFamily S c cut D n s v k) =ᵐ[volume] fun k =>
    physicalMixedDaughterRow S c cut D n v k s
  rcases hs₀ : s 0 with ⟨l,m⟩ | x <;> rcases hs₁ : s 1 with ⟨a,b⟩ | y <;>
    rcases hs₂ : s 2 with ⟨i,j⟩ | z
  all_goals try
    simp only [physicalMixedDaughterFamily, physicalMixedDaughterRow, hs₀, hs₁, hs₂, zero_apply]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))
  let g := physicalMixedSpectatorCoord S i j v
  let B := rareReturn_gapMixedBlock (volume : Measure Space3) c cut D n l m
  let M := tripleSplit_preserving.quasiMeasurePreserving
  have hG := (splitIncident_quasiPreserving (volume : Measure Space3)).comp M
  have hB := rareReturn_gapMixedBlock_ae (volume : Measure Space3) c cut D n l m g
  have hFamily : physicalMixedDaughterFamily S c cut D n s v =
      (2 * Real.sqrt 3 : ℂ) • splitToTriple (B g) := by
    simp only [physicalMixedDaughterFamily, hs₀, hs₁, hs₂, smul_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, B, g]
  rw [hFamily]
  filter_upwards [Lp.coeFn_smul (2 * Real.sqrt 3 : ℂ) (splitToTriple (B g)),
    Lp.coeFn_compMeasurePreserving (B g) tripleSplit_preserving,
    M.ae_eq_comp hB, hG.ae_eq_comp (physicalMixedSpectatorCoord_ae S i j v)] with k hs hk hb hg
  change splitToTriple (B g) k = B g _ at hk
  change B g _ = _ at hb
  change g (k 0+k 1,k 2) = S.wave 2 v ![k 2,k 0+k 1] ![tt i j,sc] at hg
  rw [hs, Pi.smul_apply, smul_eq_mul, hk, hb]
  change (2 * Real.sqrt 3 : ℂ) * (rareReturn_gapMixedCoefficient c cut D n l m (k 0,k 1) *
    g (k 0+k 1,k 2)) = _
  simp only [physicalMixedDaughterRow, hs₀, hs₁, hs₂, hg]

private theorem physicalMixedReplacedPair_qmp :
    Measure.QuasiMeasurePreserving (fun k : Shell 3 => ![k 2,k 0+k 1])
      volume (volume : Measure (Shell 2)) := by
  convert (shell_perm_preserving (Equiv.swap (0 : Fin 2) 1)).quasiMeasurePreserving.comp
    physicalTensorPair_qmp using 1
  funext k i
  fin_cases i <;> rfl

private theorem physicalMixedDaughterRow_screen (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, ∀ s : Spins 3, ∀ d,
      Screen (k d) (fun a => physicalMixedDaughterRow S c cut D n v k (Function.update s d a)) := by
  filter_upwards [physicalMixedReplacedPair_qmp.ae (S.valid 2 v).2.2] with k h s d
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases d
  · change Screen (k 0) (fun a => physicalMixedDaughterRow S c cut D n v k (Function.update s 0 a))
    rcases hs₁ : s 1 with ⟨a,b⟩ | x <;> rcases hs₂ : s 2 with ⟨i,j⟩ | y
    all_goals
      first
      | convert (screen_zero (k 0)) using 1
        funext a
        rcases a with ⟨l,m⟩ | a <;>
          simp [physicalMixedDaughterRow, hs₁, hs₂]
        done
      | skip
    have hs := screen_smul ((2 * Real.sqrt 3 : ℂ) * S.wave 2 v ![k 2,k 0+k 1] ![tt i j,sc])
      (physicalMixedCoefficient_screen c cut D n (k 0,k 1))
    convert hs using 1
    funext a
    rcases a with ⟨l,m⟩ | a
    · simp only [physicalMixedDaughterRow, Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, hs₁, hs₂, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [physicalMixedDaughterRow, Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, hs₁, hs₂, Pi.smul_apply, smul_eq_mul, mul_zero]
  · change Screen (k 1) (fun a => physicalMixedDaughterRow S c cut D n v k (Function.update s 1 a))
    rcases hs₀ : s 0 with ⟨l,m⟩ | x <;> rcases hs₂ : s 2 with ⟨i,j⟩ | y <;>
      simp [Screen, physicalMixedDaughterRow, hs₀, hs₂, tt]
  · change Screen (k 2) (fun a => physicalMixedDaughterRow S c cut D n v k (Function.update s 2 a))
    rcases hs₀ : s 0 with ⟨l,m⟩ | x <;> rcases hs₁ : s 1 with ⟨i,j⟩ | y
    all_goals try
      simpa only [physicalMixedDaughterRow, Function.update_of_ne h02,
        Function.update_of_ne h12, hs₀, hs₁]
        using (show Screen (k 2) (fun _ : Component => 0) from screen_zero (k 2))
    have hScreen : Screen (k 2) (fun a => S.wave 2 v ![k 2,k 0+k 1] ![a,sc]) := by
      have he (a : Component) : Function.update (![sc,sc] : Spins 2) 0 a = ![a,sc] := by
        funext i
        fin_cases i <;> rfl
      simpa only [he, Matrix.cons_val_zero] using h (![sc,sc]) 0
    let z := (2 * Real.sqrt 3 : ℂ) * rareReturn_gapMixedCoefficient c cut D n l m (k 0,k 1)
    obtain ⟨hSym,hTrace,hTrans⟩ := screen_smul z hScreen
    constructor
    · intro i j
      simpa only [physicalMixedDaughterRow, Function.update_of_ne h02, Function.update_of_ne h12,
        Function.update_self, hs₀, hs₁, tt, z, Pi.smul_apply, smul_eq_mul, mul_assoc] using hSym i j
    · refine ⟨?_, fun j => ?_⟩
      · simpa only [physicalMixedDaughterRow, Function.update_of_ne h02, Function.update_of_ne h12,
          Function.update_self, hs₀, hs₁, tt, z, Pi.smul_apply, smul_eq_mul, mul_assoc] using hTrace
      · simpa only [physicalMixedDaughterRow, Function.update_of_ne h02, Function.update_of_ne h12,
          Function.update_self, hs₀, hs₁, tt, z, Pi.smul_apply, smul_eq_mul, mul_assoc] using hTrans j

/-- The scalar daughter splits with the original tensor coordinate and
its momentum retained in the last slot before symmetrization. -/
theorem rareReturn_ordered_physicalMixedDaughter_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    let y := rareReturn_ordered_physicalMixedDaughterShell S c cut D n v
    (S.wave 3 y =ᵐ[volume] symmetrize (physicalMixedDaughterRow S c cut D n v)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro y
  let F := physicalMixedDaughterFamily S c cut D n
  have hF := physicalMixedDaughterFamily_ae S c cut D n v
  have ho : Ordered (fun k s => F s v k) := by
    refine ⟨fun _ => Lp.memLp _, ?_⟩
    filter_upwards [hF, physicalMixedDaughterRow_screen S c cut D n v] with k hk h s d
    have he : (fun a => F (Function.update s d a) v k) =
        (fun a => physicalMixedDaughterRow S c cut D n v k (Function.update s d a)) :=
      funext fun a => congrFun hk (Function.update s d a)
    rw [he]
    exact h s d
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalLift_wave S F v ho
  have hSym := @ae_symmetrize_congr 3 _ _ hF
  simpa only [y, rareReturn_ordered_physicalMixedDaughterShell, F] using
    (And.intro (hw.trans hSym) h₀)

end QG.Scalar.Fields
