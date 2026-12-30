import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleColour
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalInstalled

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped Classical ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Binding
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private scalarRead singleShell singleShell_preserving pairTotal_pullback openingPair_wave openingSector_congr
  openingPair_sign openingKernel_radial carrierSign_wave
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private countNumberSector countNumberSector_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_sign_event from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationEvents
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private orderedOccupation_idempotent from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

private def oddPart (S : Sectors H) (x : H.E) : H.E := (2⁻¹ : ℂ) • (x - S.sign x)

private theorem oddPart_sign (S : Sectors H) (x : H.E) :
    S.sign (oddPart S x) = -oddPart S x := by
  unfold oddPart
  rw [map_smul, map_sub, S.sign_sq, ← smul_neg, neg_sub]

private theorem oddSingle_scalar (S : Sectors H) {x : H.E} (hx : S.sign x = -x) :
    isScalarSingleWave (S.wave 1 x) := by
  filter_upwards [carrierSign_wave S x 1, S.wave_smul 1 (-1 : ℂ) x] with k hk h d hd
  have hz := hk d
  rw [hx, ← neg_one_smul ℂ x, h] at hz
  simpa only [RowSign.weight, Fin.prod_univ_one, ite_eq_right hd,
    Pi.smul_apply, smul_eq_mul, neg_one_mul, one_mul, neg_eq_self] using hz

private theorem oddPart_pairing (S : Sectors H) (x y : H.E) (hy : S.sign y = -y) :
    ⟪oddPart S x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have hS : ⟪S.sign x,y⟫_ℂ = -⟪x,y⟫_ℂ := by
    rw [← S.sign.inner_map_map (S.sign x) y, S.sign_sq, hy, inner_neg_right]
  rw [oddPart, inner_smul_left, inner_sub_left, hS]
  simp only [map_inv₀, map_ofNat]
  ring

private theorem pure_of_numberFixed (S : Sectors H) {x : H.E} {m : ℕ}
    (hx : countNumberSector S m x = x) (n : ℕ) (hn : n ≠ m) :
    S.wave n x =ᵐ[volume] 0 := by
  have h := ShellObservable.number.spectral_event S {(m : ℝ)} (measurableSet_singleton _) n x
  have hn' : (n : ℝ) ≠ (m : ℝ) := by exact_mod_cast hn
  change S.wave n (countNumberSector S m x) =ᵐ[volume] _ at h
  rw [hx] at h
  exact h.mono fun k hk => by simpa [ShellObservable.number, hn'] using hk

private theorem energy_project_pure (S : Sectors H) (c : Constants) (B : ℝ)
    {v : H.E} {m : ℕ} (hv : S.wave m v =ᵐ[volume] 0) :
    S.wave m ((S.fock c.hbar).energy.P (Iic B) v) =ᵐ[volume] 0 := by
  have h := (ShellObservable.charge c.hbar).spectral_event S (Prod.fst ⁻¹' Iic B)
    (measurable_fst measurableSet_Iic) m v
  filter_upwards [h, hv] with k hk hz
  change S.wave m (((ShellObservable.charge c.hbar).spectral S).P (Prod.fst ⁻¹' Iic B) v) k = 0
  rw [hk, hz, Pi.zero_apply, ite_self]

private theorem projectedShell_parity (S : Sectors H) (ħ wE wSq : ℝ) (T : Op H) (v : H.E) :
    S.sign (wickVertexDyadic_projectedShell S ħ wE wSq T v) =
      wickVertexDyadic_projectedShell S ħ wE wSq T (S.sign v) := by
  rw [wickVertexDyadic_projectedShell_averageOrder]
  exact (wickVertexDyadic_symmetryProjection_parity S (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) _ v).1

private theorem projectedShell_clipped {N : ℕ} (C : WickVertexCubeFamily N) (S : Sectors H)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (cap : ℕ) (F : ℕ → ℝ) (B wE wSq : ℝ)
    (U : Op H) (hU : ∀ u v, ⟪u,U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F B u v) :
    let Q := (S.fock c.hbar).energy.P (Iic B)
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    ∀ v, M (Q v) = M v := by
  intro Q M v
  have hQU : Q.comp (U.comp Q) = U := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [wickVertexDyadic_windowForm_compression C c R ρ s ℓ I S cap F le_rfl U hU, hU]
  have hSelf : Q.adjoint = Q := (S.fock c.hbar).energy.symm _ measurableSet_Iic
  have hQU' := congrArg ContinuousLinearMap.adjoint hQU
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hSelf,
    ContinuousLinearMap.comp_assoc] at hQU'
  have hComp : Q.comp (M.comp Q) = M := by
    rw [wickVertexDyadic_projectedShell_energyCompression S c.hbar wE wSq measurableSet_Iic measurableSet_Iic,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    change wickVertexDyadic_projectedShell S c.hbar wE wSq (Q.comp (U.comp Q) + Q.comp (U.adjoint.comp Q)) = M
    rw [hQU, hQU']
  have hAt (x : H.E) : Q (M (Q x)) = M x := DFunLike.congr_fun hComp x
  have hQ (x : H.E) : Q (Q x) = Q x :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb (S.fock c.hbar).energy (D := B) le_rfl).1 x
  calc
    M (Q v) = Q (M (Q (Q v))) := (hAt (Q v)).symm
    _ = M v := by rw [hQ, hAt]

private theorem opening_occupationOne_input (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    rareReturn_ordered_physicalOpeningShell S c cut D n (countNumberSector S 1 v) =
      rareReturn_ordered_physicalOpeningShell S c cut D n v := by
  have h := ShellObservable.number.spectral_event S {(1 : ℝ)} (measurableSet_singleton _) 1 v
  have hScalar :
      ∀ᵐ k ∂volume, scalarRead S (countNumberSector S 1 v) k sc = scalarRead S v k sc := by
    filter_upwards [singleShell_preserving.quasiMeasurePreserving.ae h] with k hk
    have he : S.wave 1 (countNumberSector S 1 v) (singleShell k) =
        S.wave 1 v (singleShell k) := by
      simpa [ShellObservable.number, countNumberSector] using hk
    exact congrFun he (fun _ => sc)
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    refine (openingPair_wave S c cut D n _).trans ?_
    exact (openingSector_congr c cut D n hScalar).trans (openingPair_wave S c cut D n v).symm
  · exact ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n _).2 m hm).trans
      ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n v).2 m hm).symm

private theorem opening_energy_input (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) {B : ℝ} (hB : 2*c.hbar/cutDyad D.first n ≤ B) (v : H.E) :
    let Q := (S.fock c.hbar).energy.P (Iic B)
    let O := rareReturn_ordered_physicalOpeningShell S c cut D n
    O (Q v) = O v := by
  intro Q O
  let A := ShellObservable.charge c.hbar
  have h := A.spectral_event S (Prod.fst ⁻¹' Iic B) (measurable_fst measurableSet_Iic) 1 v
  have hScalar : ∀ᵐ k ∂volume, scalarRead S (Q v) k sc =
      if c.hbar * ‖k‖ ≤ B then scalarRead S v k sc else 0 := by
    filter_upwards [singleShell_preserving.quasiMeasurePreserving.ae h] with k hk
    change S.wave 1 (Q v) (fun _ => k) =
      (if (freeTotal c.hbar (fun _ : Fin 1 => k)).1 ≤ B then S.wave 1 v (fun _ => k) else 0) at hk
    rw [freeTotal_time, Fin.sum_univ_one] at hk
    unfold scalarRead
    rw [hk]
    split <;> rfl
  have hK (z : Space3 × Space3) (i j : Axis)
      (hz : scalarRead S (Q v) (z.1+z.2) sc =
        if c.hbar * ‖z.1+z.2‖ ≤ B then scalarRead S v (z.1+z.2) sc else 0) :
      rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) (scalarRead S (Q v)) z i j =
        rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) (scalarRead S v) z i j := by
    by_cases hs : rareReturn_gapShell cut D n z = 0
    · simp [rareReturn_openingPairKernel, hs]
    · have hLeg : ‖z.1+z.2‖ < (cutDyad D.first n)⁻¹ := by
        have hj := (rareReturn_gapShell_support cut D n z hs).2.2.1 2 |>.2
        rw [show planeTriple z 2 = -(z.1+z.2) by simp [planeTriple]; abel, norm_neg] at hj
        exact hj
      have hCut : c.hbar * ‖z.1+z.2‖ ≤ B := by
        refine (mul_le_mul_of_nonneg_left hLeg.le c.quantum.le).trans ?_
        rw [div_eq_mul_inv] at hB
        exact (mul_le_mul_of_nonneg_right (by linarith [c.quantum]) (inv_nonneg.mpr (cutDyad_pos _ _).le)).trans hB
      simp only [openingKernel_radial, hz, ite_eq_left hCut]
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    filter_upwards [openingPair_wave S c cut D n (Q v), openingPair_wave S c cut D n v,
      pairTotal_pullback.ae hScalar] with k hL hR hk
    rw [hL, hR]
    funext b
    rcases hb : b 0 with ⟨i,j⟩ | e <;> rcases hb' : b 1 with ⟨i',j'⟩ | e' <;>
      simp only [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, hb, hb']
    · exact congrArg (· / (Real.sqrt 2 : ℂ)) (hK (k 0,k 1) i j hk)
    · exact congrArg (· / (Real.sqrt 2 : ℂ)) (hK (k 1,k 0) i' j' (by simpa only [add_comm] using hk))
  · exact ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n _).2 m hm).trans
      ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n v).2 m hm).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The downward block of the literal matched shell on an odd pair is the
adjoint of the Cartesian scalar opening on the same energy window. -/
theorem rareReturn_reachedPair_matchedShell_down {N : ℕ} (C : WickVertexCubeFamily N)
    (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (hℓ : 1 ≤ gapStageWidth D (cutDyad D.first n))
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)))
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) →
        ∃! t, t ∈ I ∧ k ∈ t.region)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    (hCap : ∀ a, cap < a → F a = 0) (hF₀ : F 0 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {B : ℝ} (hB : 2*c.hbar / cutDyad D.first n ≤ B)
    (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R D.rho
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) I S cap F B u v)
    (v : H.E) (hv : S.sign v = -v) :
    let s := cutDyad D.first n
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    let O := rareReturn_ordered_physicalOpeningShell S c cut D n
    countNumberSector S 1 (M v) = ((Complex.I * (c.hbar : ℂ)) • O).adjoint v := by
  intro s M O
  let P := countNumberSector S 1
  let Q := (S.fock c.hbar).energy.P (Iic B)
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  have hM (x : H.E) : M (Q x) = M x :=
    projectedShell_clipped C S c R D.rho s (gapStageWidth D s) I cap F B (C₁/s) (C₂/s^2) U hU x
  have hP (x : H.E) : P (S.sign x) = S.sign (P x) :=
    wickVertexDyadic_sign_event S ShellObservable.number (measurableSet_singleton _) x
  have hPid (x : H.E) : P (P x) = P x := orderedOccupation_idempotent S 1 x
  have hQ (x : H.E) : Q (Q x) = Q x :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb (S.fock c.hbar).energy (D := B) le_rfl).1 x
  have hQS (x : H.E) : Q (S.sign x) = S.sign (Q x) :=
    wickVertexDyadic_sign_event S (ShellObservable.charge c.hbar)
      (measurable_fst measurableSet_Iic) x
  have hOdd : S.sign (M v) = -M v := by
    change S.sign (wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint) v) = _
    rw [projectedShell_parity, hv]
    exact M.map_neg v
  have hSelf : M.adjoint = M := by
    apply wickVertexDyadic_projectedShell_selfAdjoint
    change (U + U.adjoint).adjoint = U + U.adjoint
    rw [map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  apply ext_inner_left ℂ
  intro u
  let x := oddPart S (P u)
  have hx : P x = x := by
    change P ((2⁻¹ : ℂ) • (P u - S.sign (P u))) = x
    rw [map_smul, map_sub, hP, hPid]
    rfl
  have hxPure (m : ℕ) (hm : m ≠ 1) : S.wave m (Q x) =ᵐ[volume] 0 :=
    energy_project_pure S c B (pure_of_numberFixed S hx m hm)
  have hxOdd : S.sign (Q x) = -Q x := by rw [← hQS, oddPart_sign, map_neg]
  have hOQ : O (Q x) = O x := opening_energy_input S c cut D n hB x
  have hMatched : M (Q x) = z • O (Q x) :=
    rareReturn_closingSingle_matchedShell C S c cut D n R hR hStage hℓ I hI hCover
      cap F hF hCap hF₀ hC₁ hC₂ hB U hU (Q x) hxPure (oddSingle_scalar S hxOdd) (hQ x)
  have hEval : M x = z • O x := (hM x).symm.trans (hMatched.trans (congrArg (z • ·) hOQ))
  have hOddO : O x = oddPart S (O (P u)) := by
    have hComm : O (S.sign (P u)) = S.sign (O (P u)) := openingPair_sign S c cut D n (P u)
    change O ((2⁻¹ : ℂ) • (P u - S.sign (P u))) = (2⁻¹ : ℂ) • (O (P u) - S.sign (O (P u)))
    rw [map_smul, map_sub, hComm]
  change ⟪u,P (M v)⟫_ℂ = ⟪u,(z • O).adjoint v⟫_ℂ
  calc
    _ = ⟪P u, M v⟫_ℂ := by
      rw [← P.adjoint_inner_right, countNumberSector_adjoint]
    _ = ⟪x, M v⟫_ℂ := (oddPart_pairing S (P u) (M v) hOdd).symm
    _ = ⟪M x, v⟫_ℂ := by rw [← M.adjoint_inner_right, hSelf]
    _ = ⟪z • O x,v⟫_ℂ := by rw [hEval]
    _ = ⟪z • O (P u),v⟫_ℂ := by
      rw [hOddO, inner_smul_left, inner_smul_left, oddPart_pairing S _ _ hv]
    _ = _ := by
      rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, opening_occupationOne_input S c cut D n]

end QG.Scalar.Fields
