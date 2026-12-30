import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairUpSupport

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Binding
open BindingSourceRotation (spinEntry spinWeight spinMix)
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private carrierRotation_wave restRotation carrierSign_wave from
  QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private orderedOccupation_idempotent from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private RowRotation.spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private pure_of_numberFixed energy_project_pure from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairDown
open private reachedPairOrderedRow physicalTensorScalarOrderedRow from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private physicalMixedDaughterRow from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private physicalTensorTensorRow physicalTensorTensorTerm from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private scalarTripleSpin from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open QG.Boson.TensorTests (screenCoordinate)

variable {H : Hilbert}

private theorem physicalRotation_sign (S : Sectors H) (g : Rotation) (v : H.E) :
    S.sign (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (S.sign v) := by
  apply S.ext
  intro n
  let R := restRotation g
  let V := wickVertexDyadic_physicalRotation S g
  let pull := vacancyShellIsometry R.symm n
  filter_upwards [carrierRotation_wave S g (S.sign v) n, carrierRotation_wave S g v n,
    carrierSign_wave S (V v) n,
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
      (carrierSign_wave S v n)] with k hb hv hs hp
  funext σ
  change S.wave n (S.sign (V v)) k σ = S.wave n (V (S.sign v)) k σ
  rw [hs σ, hv σ, hb σ]
  simp only [spinMix, Finset.mul_sum]
  symm
  apply Finset.sum_congr rfl
  intro τ _
  change spinWeight R σ τ * S.wave n (S.sign v) (pull k) τ = _
  change ∀ τ, S.wave n (S.sign v) (pull k) τ = RowSign.weight τ * S.wave n v (pull k) τ at hp
  rw [hp τ]
  by_cases h : spinWeight R σ τ = 0
  · rw [h, zero_mul, zero_mul, mul_zero]
  · have he : RowSign.weight σ = RowSign.weight τ := Finset.prod_congr rfl fun i _ => by
      simp only [RowRotation.spinWeight_scalar_iff R h i]
    rw [he]
    ring

private theorem rotation_zero_wave (S : Sectors H) (g : Rotation) {v : H.E} {m : ℕ}
    (hv : S.wave m v =ᵐ[volume] 0) :
    S.wave m (wickVertexDyadic_physicalRotation S g v) =ᵐ[volume] 0 := by
  have hJ := (vacancyShellIsometry_measurePreserving (restRotation g).symm m).quasiMeasurePreserving
  filter_upwards [carrierRotation_wave S g v m, hJ.ae hv] with k hk h
  funext s
  rw [hk s, h]
  simp [spinMix]

private theorem sign_zero_wave (S : Sectors H) {v : H.E} {m : ℕ}
    (hv : S.wave m v =ᵐ[volume] 0) : S.wave m (S.sign v) =ᵐ[volume] 0 := by
  filter_upwards [carrierSign_wave S v m, hv] with k hk h
  funext s
  simp only [hk s, h, Pi.zero_apply, mul_zero]

private theorem mate_zero_wave (S : Sectors H) {v : H.E} {m : ℕ}
    (hv : S.wave m v =ᵐ[volume] 0) : S.wave m (S.mate v) =ᵐ[volume] 0 :=
  (S.wave_mate v m).trans ((mateSector_congr hv).trans (ae_of_all _ fun _ => by
    funext s
    simp [mateSector]))

private theorem mate_odd (S : Sectors H) {v : H.E} (hv : S.sign v = -v) :
    S.sign (S.mate v) = -S.mate v := by
  rw [← S.sign_commutes v, hv]
  exact map_neg S.mateEquiv v

private theorem reachedPairOrderedRow_odd (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) :
    RowSign.weight s * reachedPairOrderedRow S c cut D n v k s =
      -reachedPairOrderedRow S c cut D n v k s := by
  have hScalarSpin : s = scalarTripleSpin ↔ s 0 = sc ∧ s 1 = sc ∧ s 2 = sc := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i <;> assumption
  rcases h₀ : s 0 with ⟨a,b⟩ | ⟨⟩ <;> rcases h₁ : s 1 with ⟨u,w⟩ | ⟨⟩ <;>
    rcases h₂ : s 2 with ⟨i,j⟩ | ⟨⟩ <;>
    simp [reachedPairOrderedRow, physicalMixedDaughterRow, physicalTensorScalarOrderedRow,
      physicalTensorTensorRow, physicalTensorTensorTerm, hScalarSpin, h₀, h₁, h₂, RowSign.weight,
      Fin.prod_univ_three, rareReturn_gapVertexCoefficient, rareReturn_tensorTensorScreened, tt, sc,
      screenCoordinate]
  by_cases h₀ : k 0 = 0 <;> by_cases h₁ : k 1 = 0 <;> simp [h₀, h₁]

private theorem canonicalUp_sign (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    S.sign (T v) = -T v := by
  intro T
  obtain ⟨hWave, hZero⟩ := rareReturn_reachedPair_canonicalUp_wave S c cut D n v
  rw [← neg_one_smul ℂ (T v)]
  apply S.ext
  intro m
  by_cases hm : m = 3
  · subst m
    filter_upwards [carrierSign_wave S (T v) 3, S.wave_smul 3 (-1 : ℂ) (T v), hWave]
      with k hSign hNeg hRow
    funext s
    rw [hSign s, hNeg]
    change RowSign.weight s * S.wave 3 (T v) k s = (-1 : ℂ) * S.wave 3 (T v) k s
    change S.wave 3 (T v) k = _ at hRow
    rw [hRow]
    have hWeight (σ : Equiv.Perm (Fin 3)) : RowSign.weight (s ∘ σ) = RowSign.weight s := by
      unfold RowSign.weight
      exact Equiv.prod_comp σ (fun i => if s i = sc then (-1 : ℂ) else 1)
    simp only [symmetrize, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [← hWeight σ, reachedPairOrderedRow_odd, neg_one_mul]
  · filter_upwards [carrierSign_wave S (T v) m, S.wave_smul m (-1 : ℂ) (T v), hZero m hm]
      with k hSign hNeg hF
    funext s
    rw [hSign s, hNeg]
    change RowSign.weight s * S.wave m (T v) k s = (-1 : ℂ) * S.wave m (T v) k s
    change S.wave m (T v) k = 0 at hF
    rw [hF, Pi.zero_apply, mul_zero, mul_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
/-- Once the unsigned canonical upward shell commutes with rotations and
mate on the odd input, the actual Haar, sign and mate averages retain
its whole signed Cartesian matrix. -/
theorem rareReturn_reachedPair_cartesianUp_average (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hu : S.wave 2 u =ᵐ[volume] 0) (hv : S.sign v = -v) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    (∀ g x, S.sign x = -x →
      T (wickVertexDyadic_physicalRotation S g x) = wickVertexDyadic_physicalRotation S g (T x)) →
    (T (S.mate v) = S.mate (T v)) →
    let K (x y : H.E) := ∫ p, cartesianShellContact c R D.rho ℓ s
      (S.wave 3 x) (S.wave 2 y) p ∂relativeEntry_wickShellMeasure 1
    let P (x y : H.E) := (Real.sqrt s : ℂ) * (K x y + star (K y x))
    let A (x y : H.E) := ∫ g : Rotation, P ((wickVertexDyadic_physicalRotation S g).symm x)
      ((wickVertexDyadic_physicalRotation S g).symm y) ∂rotationHaar
    let B (x y : H.E) := (A x y + A (S.sign x) (S.sign y)) / 2
    (B u v - star (B (S.mate u) (S.mate v))) / 2 = ⟪u, (Complex.I * (c.hbar : ℂ)) • T v⟫_ℂ := by
  intro s ℓ T hRot hMate K P A B
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  have hA (x y : H.E) (hx : S.wave 2 x =ᵐ[volume] 0) (hy : S.sign y = -y) :
      A x y = z * ⟪x,T y⟫_ℂ := by
    have hPoint (g : Rotation) : P ((wickVertexDyadic_physicalRotation S g).symm x)
        ((wickVertexDyadic_physicalRotation S g).symm y) = z * ⟪x,T y⟫_ℂ := by
      simp only [wickVertexDyadic_physicalRotation_symm]
      let V := wickVertexDyadic_physicalRotation S g⁻¹
      have hOdd : S.sign (V y) = -V y := by
        rw [physicalRotation_sign S g⁻¹ y, hy, map_neg]
      have hP : P (V x) (V y) = ⟪V x,z • T (V y)⟫_ℂ :=
        rareReturn_reachedPair_cartesianHermitian_matrix S c cut D n R hR hStage
          _ _ (rotation_zero_wave S _ hx) hOdd
      change P (V x) (V y) = _
      rw [hP, inner_smul_right, hRot g⁻¹ y hy, V.inner_map_map]
    have hInt := integral_congr_ae (ae_of_all rotationHaar hPoint)
    change A x y = (∫ _ : Rotation, z * ⟪x,T y⟫_ℂ ∂rotationHaar) at hInt
    simpa using hInt
  have hB (x y : H.E) (hx : S.wave 2 x =ᵐ[volume] 0) (hy : S.sign y = -y) :
      B x y = z * ⟪x,T y⟫_ℂ := by
    have hy' : S.sign (S.sign y) = -S.sign y :=
      (congrArg S.sign hy).trans (S.sign.map_neg y)
    have hComm : T (S.sign y) = S.sign (T y) := by
      rw [hy, map_neg]
      exact (canonicalUp_sign S c cut D n y).symm
    change (A x y + A (S.sign x) (S.sign y))/2 = _
    rw [hA x y hx hy, hA (S.sign x) (S.sign y) (sign_zero_wave S hx) hy',
      hComm, S.sign.inner_map_map]
    ring
  rw [hB u v hu hv, hB (S.mate u) (S.mate v) (mate_zero_wave S hu) (mate_odd S hv),
    hMate, S.anti, inner_smul_right]
  change (z * ⟪u,T v⟫_ℂ - conj (z * conj ⟪u,T v⟫_ℂ))/2 = z * ⟪u,T v⟫_ℂ
  simp only [z, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The only remaining premises for the literal upward block are the
rotation and mate covariance of the canonical unsigned shell. The clip
contains the outgoing energies using the incoming pair and the two
active daughters. -/
theorem rareReturn_reachedPair_matchedShell_up_of_covariance {N : ℕ}
    (C : WickVertexCubeFamily N) (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (hℓ : 1 ≤ gapStageWidth D (cutDyad D.first n)) (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)))
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) →
        ∃! t, t ∈ I ∧ k ∈ t.region)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (hF₀ : F 0 = 1) (hF₁ : F 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {B₀ B : ℝ} (hB₀ : 0 ≤ B₀) (hB : B₀+2*c.hbar/cutDyad D.first n ≤ B)
    (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R D.rho
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) I S cap F B u v)
    (v : H.E) (hv : S.sign v = -v)
    (hOcc : rareReturn_orderedOccupation S 2 v = v)
    (hClip : (S.fock c.hbar).energy.P (Iic B₀) v = v) :
    let s := cutDyad D.first n
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    (∀ g x, S.sign x = -x →
      T (wickVertexDyadic_physicalRotation S g x) = wickVertexDyadic_physicalRotation S g (T x)) →
    (T (S.mate v) = S.mate (T v)) →
    rareReturn_orderedOccupation S 3 (M v) = (Complex.I * (c.hbar : ℂ)) • T v := by
  intro s M T hRot hMate
  have hs : 0 < s := cutDyad_pos _ _
  have hBTo : B₀ ≤ B := le_trans (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) c.quantum.le) hs.le)) hB
  have hρ : ContDiff ℝ ∞ D.rho := contDiff_infty.mpr D.smooth
  have hρ₀ (t : ℝ) (ht : t ≤ 1/4) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).1.not_ge ht
  have hρ₁ (t : ℝ) (ht : 1 ≤ t) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).2.not_ge ht
  let P := countNumberSector S 3
  let Q := (S.fock c.hbar).energy.P (Iic B)
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  have hFix : Q v = v := by
    have he := DFunLike.congr_fun (wickVertexDyadic_windowAbsorb (S.fock c.hbar).energy hBTo).1 v
    change Q ((S.fock c.hbar).energy.P (Iic B₀) v) = (S.fock c.hbar).energy.P (Iic B₀) v at he
    rwa [hClip] at he
  have hOut : Q (T v) = T v := rareReturn_reachedPair_canonicalUp_energyFixed S c cut D n hv hClip hB
  have hPure : P (T v) = T v := rareReturn_ordered_physical_pure S 3
    (rareReturn_reachedPair_canonicalUp_wave S c cut D n v).2
  apply ext_inner_left ℂ
  intro u
  have hPid : countNumberSector S 3 (P u) = P u := orderedOccupation_idempotent S 3 u
  have hZero : S.wave 2 (Q (P u)) =ᵐ[volume] 0 :=
    energy_project_pure S c B (pure_of_numberFixed S hPid 2 (by decide))
  have hMatrix := rareReturn_reachedPair_projectedShell_matrix C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
    S cap F hF hCap hF₀ hF₁ hC₁ hC₂ (hB₀.trans hBTo) U hU v u (pure_of_numberFixed S hOcc)
  dsimp only at hMatrix
  rw [show (S.fock c.hbar).energy.P (Iic B) v = v from hFix] at hMatrix
  have hAvg := rareReturn_reachedPair_cartesianUp_average S c cut D n R hR hStage
    (Q (P u)) v hZero hv hRot hMate
  have hQSelf : Q.adjoint = Q := (S.fock c.hbar).energy.symm _ measurableSet_Iic
  change ⟪u,P (M v)⟫_ℂ = ⟪u,z • T v⟫_ℂ
  calc
    _ = ⟪P u, M v⟫_ℂ := by rw [← P.adjoint_inner_right, countNumberSector_adjoint]
    _ = ⟪Q (P u), z • T v⟫_ℂ := hMatrix.trans hAvg
    _ = ⟪P u, z • T v⟫_ℂ := by rw [← Q.adjoint_inner_right, hQSelf, map_smul, hOut]
    _ = _ := by
      rw [← P.adjoint_inner_right, show P.adjoint = P from countNumberSector_adjoint S 3,
        map_smul, hPure]

end QG.Scalar.Fields
