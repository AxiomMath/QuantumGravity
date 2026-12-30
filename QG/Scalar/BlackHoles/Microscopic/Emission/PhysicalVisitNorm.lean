import QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral
import QG.Spectral.Translations
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! Exact common squared-norm budget of the resident and last sectors. -/

noncomputable section

open MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Witness
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalVisitNorm

open private boundedAdd boundedSmul from QG.Spectral.Continuous
open private column_zero_gram from QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
open private partnerEmpty_gridCut partnerEmpty_pull_gridCut
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
open private extraction from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

set_option maxHeartbeats 1000000

private theorem bounded_sum {K : Hilbert} (S : Spectrum K) {ι : Type*}
    (I : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i, IsBoundedBorel (f i)) (v : K.E) :
    S.bounded (∑ i ∈ I, f i) v = ∑ i ∈ I, S.bounded (f i) v := by
  classical
  have hb (J : Finset ι) : IsBoundedBorel (∑ i ∈ J, f i) := by
    induction J using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact bbConst 0
    | insert i J hi hJ => rw [Finset.sum_insert hi]; exact bbAdd (hf i) hJ
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using (boundedSmul S 0 (bbConst 1) v)
  | insert i I hi hI =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, boundedAdd S (hf i) (hb I), hI]

/-- A pointwise Gram identity remains an isometry under a common
spectral resolution, including vectors entangled between the axes. -/
private theorem spectral_matrix_norm_sq {K : Hilbert} (S : Spectrum K)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ℝ → Matrix ι κ ℂ) (hA : ∀ i j, IsBoundedBorel (fun u => A u i j))
    (hGram : ∀ u, (A u)ᴴ * A u = 1) (v : κ → K.E) :
    ∑ i, ‖∑ j, S.bounded (fun u => A u i j) (v j)‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  classical
  let F (i : ι) (j : κ) := S.bounded (fun u => A u i j) (v j)
  let G (i : ι) (j k : κ) : ℝ → ℂ := fun u => conj (A u i j) * A u i k
  have hG (i : ι) (j k : κ) : IsBoundedBorel (G i j k) :=
    bbMul (bbStar (hA i j)) (hA i k)
  have hEq (j k : κ) : (∑ i, G i j k) = if j = k then 1 else 0 := by
    funext u
    have h := congrArg (fun M : Matrix κ κ ℂ => M j k) (hGram u)
    by_cases he : j = k <;> simpa [G, Finset.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply, he] using h
  have hInner :
      (∑ i, ⟪∑ j, F i j, ∑ j, F i j⟫_ℂ) = ∑ j, ⟪v j, v j⟫_ℂ := by
    calc
      _ = ∑ i, ∑ j, ∑ k, ⟪v j, S.bounded (G i j k) (v k)⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [sum_inner, inner_sum, F, G, boundedPair S (hA _ _) (hA _ _)]
        exact Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ⟪v j, S.bounded (G i j k) (v k)⟫_ℂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp_rw [← inner_sum, ← bounded_sum S Finset.univ _ (fun i => hG i _ _), hEq]
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, boundedOne]
        · intro k _ h
          rw [ite_eq_right h.symm]
          have hz := bounded_sum S (∅ : Finset ι) (fun i => G i j k) (fun i => hG i j k) (v k)
          simp only [Finset.sum_empty] at hz
          rw [hz]
        · simp
  have hRe := congrArg Complex.re hInner
  simpa only [Complex.re_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, F] using hRe

private theorem fractional_norm_sq {K : Hilbert} (S : Spectrum K) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (l : ℝ) (v : K.E) :
    ∑ i : Fin 2, ‖S.bounded (fun u => fractional χ l u i 0) v‖ ^ 2 = ‖v‖ ^ 2 := by
  let A (u : ℝ) : Matrix (Fin 2) (Fin 1) ℂ := fun i _ => fractional χ l u i 0
  have hGram (u : ℝ) : (A u)ᴴ * A u = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply Matrix.ext
    intro i j
    have he : i = j := Subsingleton.elim _ _
    change (∑ k : Fin 2, conj (fractional χ l u k 0) * fractional χ l u k 0) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) i j
    rw [he, Matrix.one_apply_eq]
    rw [Fin.sum_univ_two]
    exact column_zero_gram χ l u
  simpa only [A, Fin.sum_univ_one] using spectral_matrix_norm_sq S A
    (fun i _ => visitFractional_boundedBorel hχ l i 0) hGram (fun _ => v)

private theorem projector_split {L K : Hilbert} (I : Iso L K) (u : K.E) :
    ‖(1 - projector I) u‖ ^ 2 + ‖I.toContinuousLinearMap.adjoint u‖ ^ 2 = ‖u‖ ^ 2 := by
  let P := projector I
  let y := (1 - P) u
  have hP := QG.Scalar.Records.projector_star I
  have hY : P y = 0 := DFunLike.congr_fun (show P * (1 - P) = 0 by
    rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]) u
  have hOrth : ⟪y, P u⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hP.isSelfAdjoint.adjoint_eq, hY, inner_zero_left]
  have hSum : y + P u = u := by simp [y]
  have hNorm : ‖P u‖ = ‖I.toContinuousLinearMap.adjoint u‖ := I.norm_map _
  change ‖y‖ ^ 2 + ‖I.toContinuousLinearMap.adjoint u‖ ^ 2 = ‖u‖ ^ 2
  rw [← hNorm, pow_two, pow_two, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (P u) hOrth,
    hSum, pow_two]

variable {c : Constants} {s : QG.ScalarModel.BH.IdleLaw.Setting} {x : Realized c} {H : Harmonics} {F : Barrier}
  {d : Mesh s} {g : Gates F d} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
  (W : PartnerWalk.Data Y P)

/-- Resident and departed columns share one exact budget. The free
multiplier must preserve the original rounded vacuum subspace. -/
theorem joint_norm_sq (χ : ℝ → ℝ) (hχ : Measurable χ) (t : ℝ)
    (hfree : Commute (projector W.empty) (W.energy.bounded (forward 1 t))) (v : W.K.E) :
    (∑ i : Fin 2, ‖W.ongoing χ t i v‖ ^ 2) +
      (∑ i : Fin 3, ‖W.lastSector χ t i v‖ ^ 2) = ‖v‖ ^ 2 := by
  let u (i : Fin 2) := W.turnComponent χ t i v
  let I := W.empty
  let Q := projector I
  let U := W.energy.bounded (forward 1 t)
  have hU (w : W.K.E) : ‖U w‖ = ‖w‖ := by
    let V := QG.Spectral.unitaryPhase W.energy (forwardBB 1 t) (show
        star (forward 1 t) * forward 1 t = 1 by
      funext p
      simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, Complex.star_def]
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, forwardNorm]
      norm_num)
    exact V.norm_map w
  have hQ : Commute (1 - Q) U := (Commute.one_left U).sub_left hfree
  have hOn (i : Fin 2) : ‖W.ongoing χ t i v‖ = ‖(1 - Q) (u i)‖ := by
    change ‖((1 - Q) * U) (u i)‖ = _
    rw [hQ.eq]
    exact hU _
  have hLast :
      (∑ i : Fin 3, ‖W.lastSector χ t i v‖ ^ 2) =
        ∑ i : Fin 2, ‖I.toContinuousLinearMap.adjoint (u i)‖ ^ 2 :=
    spectral_matrix_norm_sq Y.emitted (lastTurn χ (t / period d))
      (fun i j => visitLastTurn_boundedBorel hχ _ i j) (visitLastTurn_isometry χ _)
      (fun i => I.toContinuousLinearMap.adjoint (u i))
  calc
    _ = (∑ i : Fin 2, ‖(1 - Q) (u i)‖ ^ 2) +
        (∑ i : Fin 2, ‖I.toContinuousLinearMap.adjoint (u i)‖ ^ 2) := by
      rw [hLast]
      simp only [hOn]
    _ = ∑ i : Fin 2, ‖u i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => projector_split I (u i)
    _ = ‖v‖ ^ 2 := fractional_norm_sq W.circle hχ _ v

open StationaryExterior

/-- The installed two-output exterior walk satisfies the joint norm
identity on its original rounded vacuum subspace. -/
theorem exterior_joint_norm_sq {V : StationaryContactData d} {A : Allocation d}
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (hclear : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (hdecay : ∀ m > 0, Filter.Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates V A F) m ^ n‖)
      Filter.atTop (nhds 0))
    (χ : ℝ → ℝ) (hχ : Measurable χ) (t : ℝ)
    (v : (data (P := P) V A Z E hclear hdecay).K.E) :
    let W := data (P := P) V A Z E hclear hdecay
    (∑ i : Fin 2, ‖W.ongoing χ t i v‖ ^ 2) +
      (∑ i : Fin 3, ‖W.lastSector χ t i v‖ ^ 2) = ‖v‖ ^ 2 := by
  let W := data (P := P) V A Z E hclear hdecay
  apply joint_norm_sq W χ hχ t _ v
  let I := partnerEmpty x d D
  apply clockProjection_boundedCommutes _ (QG.Scalar.Records.projector_star I) _ (forwardBB 1 t)
  intro S hS
  apply ContinuousLinearMap.ext
  intro u
  change I (extraction I ((partnerGridEnergy x d D).P S u)) =
    (partnerGridEnergy x d D).P S (I (extraction I u))
  rw [partnerEmpty_pull_gridCut x d D hS, partnerEmpty_gridCut x d D hS]

end QG.Scalar.Microscopic.PhysicalVisitNorm
