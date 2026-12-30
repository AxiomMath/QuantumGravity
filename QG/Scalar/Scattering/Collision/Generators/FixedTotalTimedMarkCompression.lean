import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogSecant
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogSecant
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalSignedCutFamily
import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

/-! Fixed-chart marked row estimates and the common occupation compression. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral BoundedInteraction

open private fixedTotalMarkedSmall_forward from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSmall
open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
open private Occupied cut cut_apply cut_inner compression compression_apply
  fixedTotalOccupationAction from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private dense_fixedTotalCoreRange from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore
open private fixedTotalOccupationCoreElement_cut
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution

/-- Forward and adjoint marked integrability and their square-root occupation price. -/
def FixedTotalTimedMarkRowBound (M : BlockLaw) (P : Four) (hP : P ∈ futureCone)
    (K : ℝ) : Prop :=
  ∀ n (u v : FixedTotalOccupationSum P hP),
    let U := fixedTotalOccupationSumWave u
    let V := fixedTotalOccupationSumWave v
    let price := K * Real.sqrt ((n+1 : ℕ) : ℝ)
    (∀ i j, Integrable (fixedTotalEntry M 0 1 n U V i j)
      (fixedTotalSpectatorMeasure 0 1 n P)) ∧
    (∀ j i, Integrable (fixedTotalEntry M 1 0 n U V j i)
      (fixedTotalSpectatorMeasure 1 0 n P)) ∧
    ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
    ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖

private theorem mass_cubic_log_bound (b : ℕ) {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) :
    m^3 * (1 + |Real.log m|)^b ≤ Real.exp 3 * b.factorial / 3^b := by
  have h := rpow_log_mass_le (α := 3) (by norm_num) hm hm₁ le_rfl b
  simpa only [one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hm.le hm₁),
    Real.rpow_ofNat,Real.one_rpow,Real.log_one,abs_zero,add_zero,one_pow,mul_one] using h

theorem exists_fixedTotalOriginalMark_timedRowBound (A : CollisionData)
    (c : Constants) (k : ℕ) (hA : A.ratio = ratio) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four} (hP : P ∈ futureCone),
      P.1 ≤ c.mass → P.1 ≤ 1 →
      FixedTotalTimedMarkRowBound (originalMarkRelativeLogBlock A c k) P hP K := by
  have hfactor := originalMarkWickLogSlot_eq_normalized_mul A c k
  obtain ⟨C, hC, b, hrow⟩ := exists_originalMarkWickLogSlot_small_square_row A c k hA
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
    (3 * Real.sqrt (C.toReal * (phaseTwo univ).toReal))
  let J := Real.exp 3 * (b.factorial : ℝ) / (3 : ℝ)^b
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K*J,mul_nonneg hK (by unfold J; positivity),?_⟩
  intro P hP hCap h₁ n u v U V price
  let D := P.1
  have hD : D ∈ Ioc (0 : ℝ) (c.mass) := ⟨(norm_nonneg _).trans_lt hP,hCap⟩
  have hPD : P.1 ≤ D := le_rfl
  let M := originalMarkRelativeLogBlock A c k
  let rawPrice := K * D^3 * (1 + |Real.log D|)^b * Real.sqrt ((n+1 : ℕ) : ℝ)
  have hPrice : rawPrice ≤ price := by
    change K * D^3 * (1+|Real.log D|)^b * _ ≤ (K*J) * _
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass_cubic_log_bound b hD.1 h₁) hK) (Real.sqrt_nonneg _)
  have hW : C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hf (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        rawPrice * ‖u (0+n)‖ * ‖v (1+n)‖ :=
    fixedTotalMarkedSmall_forward M hD.1.le b (J := 3) (by norm_num) hP hPD n u v
      (fun i j => (fixedTotalOriginalMarkLog_entry_bound A c k hfactor hW (hrow D hD) hP hPD n u v i j).2)
  have hE (w z : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :=
    fixedTotalOriginalMarkLog_entry_bound A c k hfactor hW (hrow D hD) hP hPD n w z i j
  refine ⟨fun i j => (hE u v i j).1, ?_, (hf u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)) (norm_nonneg _)), ?_⟩
  · exact fun j i => integrable_fixedTotalMarked_entry_adjoint M
      (symmetric_originalMarkRelativeLogBlock A c k) P n V U i j (hE v u i j).1
  · rw [fixedTotalLifted_adjoint M (symmetric_originalMarkRelativeLogBlock A c k) P 0 1 n V U,
      Complex.norm_conj]
    exact (hf v u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)) (norm_nonneg _))


theorem exists_fixedTotalAddedMark_timedRowBound (A : CollisionData)
    (c : Constants) (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four} (hP : P ∈ futureCone),
      P.1 ≤ 1 / c.vertex → P.1 ≤ 1 →
      FixedTotalTimedMarkRowBound (addedMarkRelativeLogBlock A c k) P hP K := by
  obtain ⟨_, _, _, hpoint⟩ := exists_addedMarkRelativeLogSlot_envelope A c k hA
  have hfactor (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
      (hp : total p ∈ futureCone) (hq : total p = total q) :=
    (hpoint p q a i j hp hq).1
  obtain ⟨C, hC, b, hrow⟩ := exists_addedMarkRelativeLogSlot_small_square_row A c k hA
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
    (3 * Real.sqrt (C.toReal * (phaseTwo univ).toReal))
  let J := Real.exp 3 * (b.factorial : ℝ) / (3 : ℝ)^b
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K*J,mul_nonneg hK (by unfold J; positivity),?_⟩
  intro P hP hCap h₁ n u v U V price
  let D := P.1
  have hD : D ∈ Ioc (0 : ℝ) (1 / c.vertex) := ⟨(norm_nonneg _).trans_lt hP,hCap⟩
  have hPD : P.1 ≤ D := le_rfl
  let M := addedMarkRelativeLogBlock A c k
  let rawPrice := K * D^3 * (1 + |Real.log D|)^b * Real.sqrt ((n+1 : ℕ) : ℝ)
  have hPrice : rawPrice ≤ price := by
    change K * D^3 * (1+|Real.log D|)^b * _ ≤ (K*J) * _
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass_cubic_log_bound b hD.1 h₁) hK) (Real.sqrt_nonneg _)
  have hW : C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hf (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        rawPrice * ‖u (0+n)‖ * ‖v (1+n)‖ :=
    fixedTotalMarkedSmall_forward M hD.1.le b (J := 3) (by norm_num) hP hPD n u v
      (fun i j => (fixedTotalAddedMarkLog_entry_bound A c k hfactor hW (hrow D hD) hP hPD n u v i j).2)
  have hE (w z : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :=
    fixedTotalAddedMarkLog_entry_bound A c k hfactor hW (hrow D hD) hP hPD n w z i j
  refine ⟨fun i j => (hE u v i j).1, ?_, (hf u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)) (norm_nonneg _)), ?_⟩
  · exact fun j i => integrable_fixedTotalMarked_entry_adjoint M
      (symmetric_addedMarkRelativeLogBlock A c k) P n V U i j (hE v u i j).1
  · rw [fixedTotalLifted_adjoint M (symmetric_addedMarkRelativeLogBlock A c k) P 0 1 n V U,
      Complex.norm_conj]
    exact (hf v u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)) (norm_nonneg _))


/-- Build the exact marked cutoffs from their occupation row estimate. -/
theorem exists_fixedTotal_timedMark_compressions (M : BlockLaw)
    (hM : FixedTotalMarkedSupport M) (hs : SymmetricBlocks M)
    {P : Four} (hP : P ∈ futureCone) {K : ℝ} (hK : 0 ≤ K)
    (h : FixedTotalTimedMarkRowBound M P hP K) :
    let H := fixedTotalOccupationSumHilbert P hP
    ∃ T : ℕ → Op H,
      (∀ N (u v : H.E), ⟪v,T N u⟫_ℂ = fixedTotalLiftElement M P N
        (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) ∧
      (∀ N, ‖T N‖ ≤ (2*K+1)*((N : ℝ)+1)) ∧
      ∀ {α β : ℝ} (hβ : 0 ≤ β) (hgap : β < α) (N : ℕ),
        ‖(fixedTotalWeightCut β hβ N).comp
            ((T N).comp (fixedTotalWeightDecode α (hβ.trans hgap.le)))‖ ≤
          3 * (2*K+1) * Real.exp β * (2 + (α-β)⁻¹) := by
  intro H
  let D := fixedTotalFiniteOccupations P hP
  let J := 2*K+1
  have hJ : 0 < J := by unfold J; positivity
  have hdata (n : ℕ) (u v : H.E) := h n u v
  have hI : ∀ N, FixedTotalCompressionIntegrable M P hP N :=
    fixedTotalMarked_compressionIntegrable M hM
      (fun n u v => (hdata n u v).1) (fun n u v => (hdata n u v).2.1)
  have hcol₀ := fixedTotalMarkedCore_column_bound M hM hK
    (fun n u v => (hdata n u v).2.2.1)
    (fun n u v => (hdata n u v).2.2.2)
  have hcol (n : ℕ) (u v : D) (hu : ∀ m > n, u.val m = 0) :
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ J * ((n : ℝ)+1) * ‖u‖ * ‖v‖ := by
    refine (hcol₀ n u v hu).trans ?_
    have hJ' : 2 * K ≤ J := by unfold J; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJ' (by positivity)) (norm_nonneg _)) (norm_nonneg _)
  have hB (u : D) : ∃ K' : ℝ, ∀ v : D, ‖fixedTotalOccupationCoreElement M u v‖ ≤ K' * ‖v‖ :=
    ⟨J * ((u.property.choose : ℝ)+1) * ‖u‖,
      fun v => hcol u.property.choose u v u.property.choose_spec⟩
  let T := fixedTotalOccupationCoreOperator M hs hI hB
  have hnorm (N : ℕ) (u : T.domain) (hu : u.val ∈ Occupied N) :
      ‖T u‖ ≤ J * ((N : ℝ)+1) * ‖u‖ :=
    rieszCoreOperator_norm_le dense_fixedTotalCoreRange
      (fixedTotalOccupationCoreForm M hs hI) hB u (J * ((N : ℝ)+1) * ‖u‖)
      (by positivity) (fun v => hcol N u v hu)
  let hprop (n : ℕ) (u : T.domain) (hu : u.val ∈ Occupied n) : T u ∈ Occupied (n+1) :=
    fixedTotalOccupationCoreOperator_upper_step M hs hI hB
      (fixedTotalMarked_upper_step M hM) u hu
  let F := fixedTotalOccupationAction T rfl
    (fixedTotalOccupationCoreOperator_symmetric M hs hI hB) hJ hnorm hprop
  have hcut (N : ℕ) (u : H.E) : F.compression N u ∈ F.core N := by
    intro j hj
    change compression T rfl J hJ.le hnorm N u j = 0
    rw [compression_apply (P := P) (hP := hP) T rfl J hJ.le hnorm N u,
      cut_apply, ite_eq_right (Nat.not_le_of_lt hj)]
  refine ⟨F.compression, ?_, ?_, ?_⟩
  · intro N u v
    let z : T.domain := ⟨(cut N u : H.E), (cut N u).property⟩
    have he : F.compression N u = (cut N (T z) : H.E) :=
      compression_apply (P := P) (hP := hP) T rfl J hJ.le hnorm N u
    calc
      ⟪v, F.compression N u⟫_ℂ = ⟪v, (cut N (T z) : H.E)⟫_ℂ := by rw [he]
      _ = ⟪(cut N v : H.E), T z⟫_ℂ := (cut_inner N v (T z)).symm
      _ = fixedTotalOccupationCoreElement M (cut N u) (cut N v) :=
        fixedTotalOccupationCoreOperator_inner M hs hI hB (cut N u) (cut N v)
      _ = _ := fixedTotalOccupationCoreElement_cut M N u v
  · exact F.norm_le
  · intro α β hβ hgap N
    exact norm_fixedTotal_weighted_oneStep_compression hβ hgap F
      (fun _ _ => Iff.rfl) hcut N N

end QG.Scalar.Scattering
