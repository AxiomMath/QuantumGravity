import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRawBand
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectionLinear
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSquareFloor

/-! The original low-count defect survives physical symmetry before averaging. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

/-- Equality of the translated modes below the common count threshold
lifts to both sides of the all-sector upward physical window operators. -/
theorem wickVertexDyadic_windowRaw_lowBand {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap refCap : ℕ) (F G : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hG : ∀ a, |G a| ≤ 1)
    (hCap : ∀ a, cap < a → F a = 0) (hRef : ∀ a, refCap < a → G a = 0)
    {threshold : ℝ} (hEqual : ∀ a : ℕ, (a : ℝ) < threshold → F a = G a)
    (D : ℝ) (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S refCap G D u v) :
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold+1))
    (U - V).comp P = 0 ∧ P.comp (U - V) = 0 := by
  intro ann ha P
  let Q := (S.fock c.hbar).energy.P (Iic D)
  let τ := WickVertexShellIndex I
  let d (t : τ) (j : Fin 3) := (t.1 j).val.1
  let i (t : τ) (j : Fin 3) := (t.1 j).val.2
  let l (t : τ) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
  have hQP (x : H.E) : Q (P x) = P (Q x) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
      (relativeEntry_countBandNumber ann ha) (measurable_fst measurableSet_Iic) measurableSet_Iio) x
  have hContact (t : τ) (n : Fin 9 → ℕ) (m : ℕ) (u v : H.E) :
      wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u (P v) =
        wickVertexDyadic_shellContact C c R ρ s ℓ t S refCap G n m u (P v) ∧
      wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (P u) v =
        wickVertexDyadic_shellContact C c R ρ s ℓ t S refCap G n m (P u) v := by
    have hCube (j : Fin 3) : wickVertexHalfOpenCube ((2 : ℝ)^(l t n j).ring * (1 / (N : ℝ)))
          (l t n j).cell.val ⊆ ann := by
      obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
      exact wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
        hs (d t j) (i t j) hk hk'
    obtain ⟨hL, hR⟩ := wickVertexDyadic_rawRow_lowBand C (l t n) S c.quantum.ne' m cap refCap
      ha hCube F G hF hG hCap hRef hEqual u v
    unfold wickVertexDyadic_shellContact
    exact ⟨congrArg (_ * ·) hL, congrArg (_ * ·) hR⟩
  have hRight (u v : H.E) : ⟪u, U (P v)⟫_ℂ = ⟪u, V (P v)⟫_ℂ := by
    rw [hU, hV]
    unfold wickVertexDyadic_windowForm
    change (∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q u) (Q (P v))) =
      ∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S refCap G n m (Q u) (Q (P v))
    rw [hQP v]
    exact Finset.sum_congr rfl fun t _ => tsum_congr fun n => tsum_congr fun m =>
      (hContact t n m (Q u) (Q v)).1
  have hLeft (u v : H.E) : ⟪P u, U v⟫_ℂ = ⟪P u, V v⟫_ℂ := by
    rw [hU, hV]
    unfold wickVertexDyadic_windowForm
    change (∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q (P u)) (Q v)) =
      ∑ t : τ, ∑' n, ∑' m, wickVertexDyadic_shellContact C c R ρ s ℓ t S refCap G n m (Q (P u)) (Q v)
    rw [hQP u]
    exact Finset.sum_congr rfl fun t _ => tsum_congr fun n => tsum_congr fun m =>
      (hContact t n m (Q u) (Q v)).2
  have hSelf : P.adjoint = P := ((relativeEntry_countBandNumber ann ha).spectral S).symm _ measurableSet_Iio
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.sub_comp, sub_eq_zero]
    exact ContinuousLinearMap.ext fun v => ext_inner_left ℂ (fun u => hRight u v)
  · rw [ContinuousLinearMap.comp_sub, sub_eq_zero]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    change ⟪u, P (U v)⟫_ℂ = ⟪u, P (V v)⟫_ℂ
    calc
      ⟪u, P (U v)⟫_ℂ = ⟪P u, U v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hSelf]
      _ = ⟪P u, V v⟫_ℂ := hLeft u v
      _ = ⟪u, P (V v)⟫_ℂ := by symm; rw [← ContinuousLinearMap.adjoint_inner_left, hSelf]

/-- The physical spatial projection preserves the cutoff defect on
both sides of the active count and both original input energy floors. -/
theorem wickVertexDyadic_projectedDefect_floors {H : Hilbert} (S : Sectors H)
    {ħ e : ℝ} (hħ : 0 ≤ ħ) (he : 0 ≤ e) {J : Set ℝ} (hJ : MeasurableSet J)
    (hAnn : ∀ x ∈ J, e ≤ ħ*x) (wE wSq a : ℝ) (T : Op H) :
    let ann := {k : Space3 | ‖k‖ ∈ J}
    let ha : MeasurableSet ann := hJ.preimage continuous_norm.measurable
    let N := relativeEntry_countBandNumber ann ha
    let P := (N.spectral S).P (Iio a)
    let M := wickVertexDyadic_projectedShell S ħ wE wSq T
    T.comp P = 0 → P.comp T = 0 →
    M.comp P = 0 ∧ P.comp M = 0 ∧
      M.comp ((S.fock ħ).energy.P (Iio (e*a))) = 0 ∧
      M.comp (((relativeEntry_countSquareEnergy ħ).spectral S).P (Iio (e^2*a))) = 0 := by
  intro ann ha N P M hRight hLeft
  have hRadial (p : Set ℝ) (n : ℕ) (k l : Shell n) (h : ∀ i, ‖k i‖ = ‖l i‖) :
      N.value n k ∈ p ↔ N.value n l ∈ p := by
    change (∑ i : Fin n, if ‖k i‖ ∈ J then (1 : ℝ) else 0) ∈ p ↔
      (∑ i : Fin n, if ‖l i‖ ∈ J then (1 : ℝ) else 0) ∈ p
    simp only [h]
  have hAll : (N.spectral S).P univ = ContinuousLinearMap.id ℂ H.E := (N.spectral S).unit
  have hPR := wickVertexDyadic_physicalSymmetry_radialBlock S N MeasurableSet.univ (hRadial univ)
    N (measurableSet_Iio (a := a)) (hRadial _) T (by rwa [hAll, ContinuousLinearMap.id_comp])
  have hPL := wickVertexDyadic_physicalSymmetry_radialBlock S N (measurableSet_Iio (a := a)) (hRadial _)
    N MeasurableSet.univ (hRadial univ) T (by rwa [hAll, ContinuousLinearMap.comp_id])
  rw [hAll, ContinuousLinearMap.id_comp] at hPR
  rw [hAll, ContinuousLinearMap.comp_id] at hPL
  have hMR := wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq N N
    MeasurableSet.univ (measurableSet_Iio (a := a)) (hRadial univ) (hRadial _) T
    (by rwa [hAll, ContinuousLinearMap.id_comp])
  have hML := wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq N N
    (measurableSet_Iio (a := a)) MeasurableSet.univ (hRadial _) (hRadial univ) T
    (by rwa [hAll, ContinuousLinearMap.comp_id])
  rw [hAll, ContinuousLinearMap.id_comp] at hMR
  rw [hAll, ContinuousLinearMap.comp_id] at hML
  exact ⟨hMR, hML, relativeEntry_countBand_defect_twoFloors S hħ he ha
    (fun k hk => hAnn ‖k‖ hk) (wickVertexDyadic_physicalSymmetry S T)
    hPR wE wSq wickVertexPlateauWindow_integrable⟩

/-- Compare the actual two physical window forms after the projection
and both ordered averages. The auxiliary reference matches the
physical profile below the common threshold. -/
theorem wickVertexDyadic_projectedWindowDefect {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap refCap : ℕ) (F G : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hG : ∀ a, |G a| ≤ 1)
    (hCap : ∀ a, cap < a → F a = 0) (hRef : ∀ a, refCap < a → G a = 0)
    {threshold : ℝ} (hEqual : ∀ a : ℕ, (a : ℝ) < threshold → F a = G a)
    (D wE wSq : ℝ) (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S refCap G D u v) :
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold+1))
    let e := c.hbar / (24*s*ℓ)
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) -
      wickVertexDyadic_projectedShell S c.hbar wE wSq (V + V.adjoint)
    M.comp P = 0 ∧ P.comp M = 0 ∧
      M.comp (E.P (Iio (e*(threshold+1)))) = 0 ∧
      M.comp (Sq.P (Iio (e^2*(threshold+1)))) = 0 := by
  intro ann ha P e E Sq M
  obtain ⟨hRight, hLeft⟩ := wickVertexDyadic_windowRaw_lowBand C c R ρ hs hℓ I hI S cap refCap
    F G hF hG hCap hRef hEqual D U V hU hV
  have hSelf : P.adjoint = P := ((relativeEntry_countBandNumber ann ha).spectral S).symm _ measurableSet_Iio
  have hAdjRight := congrArg ContinuousLinearMap.adjoint hLeft
  have hAdjLeft := congrArg ContinuousLinearMap.adjoint hRight
  rw [ContinuousLinearMap.adjoint_comp, hSelf, map_zero] at hAdjRight hAdjLeft
  let T := U - V + (U - V).adjoint
  have hT : T = (U + U.adjoint) - (V + V.adjoint) := by
    unfold T
    simp only [map_sub]
    abel
  have hRight' : T.comp P = 0 := by
    unfold T
    rw [ContinuousLinearMap.add_comp, hRight, hAdjRight, add_zero]
  have hLeft' : P.comp T = 0 := by
    unfold T
    rw [ContinuousLinearMap.comp_add, hLeft, hAdjLeft, add_zero]
  have he : 0 ≤ e := div_nonneg c.quantum.le (mul_nonneg (mul_nonneg (by norm_num) hs.le) (by linarith))
  have hAnn (x : ℝ) (hx : x ∈ Icc (1 / (24*s*ℓ)) (6/s)) : e ≤ c.hbar*x := by
    exact (div_eq_mul_inv c.hbar (24*s*ℓ)).le.trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hx.1) c.quantum.le)
  have h := wickVertexDyadic_projectedDefect_floors S c.quantum.le he measurableSet_Icc
    hAnn wE wSq (threshold+1) T hRight' hLeft'
  rwa [hT, wickVertexDyadic_projectedShell_sub] at h

end QG.Scalar.Fields
