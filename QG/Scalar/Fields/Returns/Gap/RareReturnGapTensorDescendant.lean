import QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

/-! The weighted tensor-daughter path to two tensors and one scalar. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private tensorIncident_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorInsertion
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private ae_symmetrize_congr symmetrizedSpinCoord symmetrizedSpinCoord_norm
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private tensorScreen_finset_sum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private spectator unitIncident_fst_preserving attachUnit attachUnit_preserving attachUnit_apply
  tensorScalarDescendantFactor scalarDescendantWeight scalarDescendantWeight_symmetrize
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant

private def tensorDescendantRow (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ)
    (f : Space3 → ℂ) (k : Shell 3) (i j : Axis) (x y : Component) : ℂ :=
  rareReturn_gapVertexCoefficient cut D b (rareReturn_tensorTensorScreened c i j x y)
    (k 0,k 1) * (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) *
      f (k 0+k 1+k 2))

private def tensorDescendantWave (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ)
    (f : Space3 → ℂ) (k : Shell 3) (s : Spins 3) : ℂ :=
  if s 2 = sc then
    tensorScalarDescendantFactor * ∑ i : Axis, ∑ j : Axis,
      tensorDescendantRow c cut D a b f k i j (s 0) (s 1)
  else 0

private theorem tensorDescendantRow_left (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (f : Space3 → ℂ) (k : Shell 3) (i j : Axis) (y : Component) :
    Screen (k 0) (fun x => tensorDescendantRow c cut D a b f k i j x y) := by
  let z : SplitPlane := (k 0,k 1)
  let M : ℂ := (rareReturn_gapShell cut D b z / rareSplitGap z : ℝ) *
    (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) * f (k 0+k 1+k 2))
  convert screen_smul M (rareReturn_tensorTensorScreened_left c i j y z) using 1
  funext x
  unfold tensorDescendantRow rareReturn_gapVertexCoefficient
  simp only [Pi.smul_apply, smul_eq_mul, M, z]
  ring

private theorem tensorDescendantRow_right (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (f : Space3 → ℂ) (k : Shell 3) (i j : Axis) (x : Component) :
    Screen (k 1) (fun y => tensorDescendantRow c cut D a b f k i j x y) := by
  let z : SplitPlane := (k 0,k 1)
  let M : ℂ := (rareReturn_gapShell cut D b z / rareSplitGap z : ℝ) *
    (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) * f (k 0+k 1+k 2))
  convert screen_smul M (rareReturn_tensorTensorScreened_right c i j x z) using 1
  funext y
  unfold tensorDescendantRow rareReturn_gapVertexCoefficient
  simp only [Pi.smul_apply, smul_eq_mul, M, z]
  ring

private theorem tensorDescendantWave_screen (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (f : Space3 → ℂ) (k : Shell 3) (s : Spins 3) (d : Fin 3) :
    Screen (k d) (fun x => tensorDescendantWave c cut D a b f k (Function.update s d x)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases d
  · change Screen (k 0) (fun x => tensorDescendantWave c cut D a b f k (Function.update s 0 x))
    by_cases hs : s 2 = sc
    · have h := screen_smul tensorScalarDescendantFactor
        (tensorScreen_finset_sum (k 0) Finset.univ
          (fun i : Axis => ∑ j : Axis, fun x => tensorDescendantRow c cut D a b f k i j x (s 1))
          fun i _ => tensorScreen_finset_sum _ Finset.univ _ fun j _ =>
            tensorDescendantRow_left c cut D a b f k i j (s 1))
      convert h using 1
      funext x
      simp only [tensorDescendantWave, Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, hs, ite_true, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    · simpa only [tensorDescendantWave, Function.update_of_ne h02.symm, hs, ite_false]
        using (show Screen (k 0) (fun _ : Component => 0) from screen_zero (k 0))
  · change Screen (k 1) (fun y => tensorDescendantWave c cut D a b f k (Function.update s 1 y))
    by_cases hs : s 2 = sc
    · have h := screen_smul tensorScalarDescendantFactor
        (tensorScreen_finset_sum (k 1) Finset.univ
          (fun i : Axis => ∑ j : Axis, fun y => tensorDescendantRow c cut D a b f k i j (s 0) y)
          fun i _ => tensorScreen_finset_sum _ Finset.univ _ fun j _ =>
            tensorDescendantRow_right c cut D a b f k i j (s 0))
      convert h using 1
      funext y
      simp only [tensorDescendantWave, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h12.symm, hs, ite_true, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    · simpa only [tensorDescendantWave, Function.update_of_ne h12.symm, hs, ite_false]
        using (show Screen (k 1) (fun _ : Component => 0) from screen_zero (k 1))
  · change Screen (k 2) (fun x => tensorDescendantWave c cut D a b f k (Function.update s 2 x))
    simp [Screen, tensorDescendantWave, tt, sc]

private theorem weightedDescendantCoord (c : Constants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (i j : Axis)
      (V : SplitPlane → ℂ) (_hVmeas : Measurable V) (C : ℝ) (_hC : 0 ≤ C)
      (_hV : ∀ z, rareReturn_gapShell cut D b z ≠ 0 →
        ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
      {L R p : ℝ}, 0 < L → 0 < R → 0 ≤ p → ∀ f : Lp ℂ 2 (volume : Measure Space3),
      (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      let B := 4 * c.hbar * R * w * (1+8*v)
      ∃ G : SpinWave 3, (G =ᵐ[volume] fun k => scalarDescendantWeight c L p k *
        (rareReturn_gapVertexCoefficient cut D b V (k 0,k 1) *
          (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) * f (k 0+k 1+k 2)))) ∧
        ‖G‖ ≤ (1+B)^p * Real.sqrt (A * C^2 * R^4 * w^9 * v^5 / L^4) * ‖f‖ := by
  obtain ⟨A, hA, hAnnular⟩ := rareReturn_gapTensorTwoBlock_annular c
  refine ⟨A, hA, ?_⟩
  intro cut D a b i j V hVmeas C hC hV L R p hL hR hp f hf w v B
  let fp := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
  have hinput := Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving
  have hf' : ∀ᵐ x ∂incidentMeasure spectator, fp x ≠ 0 → ‖x.1‖ ≤ R/L := by
    filter_upwards [hinput, unitIncident_fst_preserving.quasiMeasurePreserving.ae hf] with x hx h
    change fp x = f x.1 at hx
    rwa [hx]
  let K := A * C^2 * R^4 * w^9 * v^5 / L^4
  have hw : 0 < w := gapWidth_pos _ _
  have hv : 0 < v := gapWidth_pos _ _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let P := rareReturn_gapTensorTwoBlock spectator c cut D a b i j V hVmeas C hC hV fp
  have hP : ‖P‖ ≤ Real.sqrt K * ‖f‖ := by
    have h := hAnnular spectator cut D a b i j V hVmeas C hC hV hL hR fp hf'
    change ‖P‖^2 ≤ K * ‖fp‖^2 at h
    have hfp : ‖fp‖ = ‖f‖ := LinearIsometry.norm_map _ _
    rw [hfp, ← Real.sq_sqrt hK, ← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h
  obtain ⟨U, hU, hUN⟩ := rareReturn_gapTensorTwoBlock_weighted spectator c cut D a b i j
    V hVmeas C hC hV hL hR hp fp hf'
  let G := Lp.compMeasurePreservingₗᵢ ℂ attachUnit attachUnit_preserving U
  refine ⟨G, ?_, ?_⟩
  · have hPae := rareReturn_gapTensorTwoBlock_ae spectator c cut D a b i j V hVmeas C hC hV fp
    have hsource := (splitIncident_quasiPreserving spectator).comp
      ((tensorIncident_preserving spectator).quasiMeasurePreserving.comp
        (splitIncident_quasiPreserving (incidentMeasure spectator)))
    have ha := attachUnit_preserving.quasiMeasurePreserving
    filter_upwards [Lp.coeFn_compMeasurePreserving U attachUnit_preserving, ha.ae_eq_comp hU,
      ha.ae_eq_comp hPae, (hsource.comp ha).ae_eq_comp hinput] with k hk hU hP hinput
    change Lp.compMeasurePreserving attachUnit attachUnit_preserving U k = _
    rw [hk]
    change U (attachUnit k) = _
    change U (attachUnit k) = _ * P (attachUnit k) at hU
    change P (attachUnit k) = _ at hP
    rw [hU, hP]
    change fp (k 0+k 1+k 2, ()) = f (k 0+k 1+k 2) at hinput
    rw [scalarDescendantWeight, Fin.sum_univ_three]
    simp only [Function.comp_apply, attachUnit_apply, hinput]
  · change ‖G‖ ≤ (1+B)^p * Real.sqrt K * ‖f‖
    have hB : 0 ≤ 1+B := by dsimp only [B]; positivity [c.quantum]
    rw [show ‖G‖ = ‖U‖ from LinearIsometry.norm_map _ _, mul_assoc]
    exact hUN.trans (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hB _))

/-- Two ordered shells on the tensor-daughter path produce a pure
three-particle carrier vector with two tensor slots and a scalar
spectator. The actual weighted symmetric norm is bounded by the
annular component price and finite spin factors. -/
theorem rareReturn_tensorTensorDescendant_weighted (c : Constants) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {H : Hilbert} (S : Sectors H)
      (cut : ShearCut) (D : RareGapCut) (a b : ℕ) {L R p : ℝ},
      0 < L → 0 < R → 0 ≤ p → ∀ f : Lp ℂ 2 (volume : Measure Space3),
      (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      let B := 4 * c.hbar * R * w * (1+8*v)
      ∃ y : H.E,
        S.wave 3 y =ᵐ[volume] (fun k s => scalarDescendantWeight c L p k *
          symmetrize (tensorDescendantWave c cut D a b f) k s) ∧
        (∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) ∧
        ‖y‖ ≤ Real.sqrt (Fintype.card (Spins 3)) *
          (‖tensorScalarDescendantFactor‖ * 9 *
            ((1+B)^p * Real.sqrt (A * C^2 * R^4 * w^9 * v^5 / L^4) * ‖f‖)) := by
  obtain ⟨A, hA, hcoord⟩ := weightedDescendantCoord c
  obtain ⟨C, hC, hvertex⟩ := rareReturn_tensorTensorScreened_bound c
  refine ⟨A,C,hA,hC,?_⟩
  intro H S cut D a b L R p hL hR hp f hf w v B
  let Q := (1+B)^p * Real.sqrt (A * C^2 * R^4 * w^9 * v^5 / L^4) * ‖f‖
  have hQ : 0 ≤ Q := by
    have hw : 0 < w := gapWidth_pos _ _
    have hv : 0 < v := gapWidth_pos _ _
    dsimp only [Q, B]
    positivity [c.quantum]
  have hG (s : Spins 3) (i j : Axis) := hcoord cut D a b i j
    (rareReturn_tensorTensorScreened c i j (s 0) (s 1))
    (rareReturn_tensorTensorScreened_measurable c i j (s 0) (s 1)) C hC
    (fun z hz => hvertex cut D b i j (s 0) (s 1) z hz) hL hR hp f hf
  choose G hGae hGnorm using hG
  let g (s : Spins 3) : SpinWave 3 :=
    if s 2 = sc then tensorScalarDescendantFactor • ∑ i : Axis, ∑ j : Axis, G s i j else 0
  have hg : (fun k s => g s k) =ᵐ[volume] (fun k s =>
      scalarDescendantWeight c L p k * tensorDescendantWave c cut D a b f k s) := by
    apply (ae_all_iff.mpr (fun s : Spins 3 => ?_)).mono
    · intro k hk
      exact funext hk
    by_cases hs : s 2 = sc
    · have hsum := ae_all_iff.mpr (fun i : Axis => Lp.coeFn_finsetSum Finset.univ (G s i))
      have hG' := ae_all_iff.mpr fun i : Axis => ae_all_iff.mpr (hGae s i)
      filter_upwards [Lp.coeFn_smul tensorScalarDescendantFactor (∑ i, ∑ j, G s i j),
        Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, G s i j), hsum, hG'] with k h₁ h₂ h₃ h₄
      simp only [g, hs, ite_true, h₁, Pi.smul_apply, h₂, Finset.sum_apply,
        smul_eq_mul, h₃, h₄, tensorDescendantWave, tensorDescendantRow, ← Finset.mul_sum]
      exact mul_left_comm _ _ _
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk
      simp only [g, hs, ite_false, hk, Pi.zero_apply, tensorDescendantWave, mul_zero]
  have hOrdered : Ordered (fun k s => g s k) := by
    refine ⟨fun s => Lp.memLp _, hg.mono fun k hk s d => ?_⟩
    convert screen_smul (scalarDescendantWeight c L p k)
      (tensorDescendantWave_screen c cut D a b f k s d) using 1
    funext x
    exact congrFun hk (Function.update s d x)
  obtain ⟨y, hy, hz, hn⟩ := rareReturn_liftOccupation S g hOrdered
  refine ⟨y, hy.trans ((ae_symmetrize_congr hg).trans ?_), hz, ?_⟩
  · exact ae_of_all _ fun k => funext (scalarDescendantWeight_symmetrize c L p _ k)
  let M := ‖tensorScalarDescendantFactor‖ * 9 * Q
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hgN (s : Spins 3) : ‖g s‖ ≤ M := by
    by_cases hs : s 2 = sc
    · simp only [g, hs, ite_true, norm_smul, M, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      simp_rw [show (9 : ℝ) = ∑ _i : Axis, ∑ _j : Axis, (1 : ℝ) by norm_num]
      simp only [Finset.sum_mul, one_mul]
      exact Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => hGnorm s i j)
    · simpa only [g, hs, ite_false, norm_zero] using hM
  change ‖y‖ ≤ Real.sqrt (Fintype.card (Spins 3)) * M
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hn, mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum fun s _ =>
    pow_le_pow_left₀ (norm_nonneg _) (symmetrizedSpinCoord_norm g hgN s) 2).trans_eq ?_
  simp

end QG.Scalar.Fields
