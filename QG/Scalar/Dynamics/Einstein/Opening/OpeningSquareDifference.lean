import QG.Scalar.Laboratory.Newton.Flow.NewtonWeakColumn
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareClip

/-! The square exponential through the disjoint visible sum and
through both guards of the bounded subtraction. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : ℕ → ℕ → Op completedHilbert} {T : ℕ → Op completedHilbert}
    {θ R κ : ℝ}

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

open MeasureTheory
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_count middle_wave middle_project)
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private disjointProjections_sum norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff
open private visibleProjection_star visibleProjection_finiteCount
  from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private norm_le_of_inner_self from QG.Scalar.Laboratory.Newton.Flow.NewtonWeakColumn

theorem OpeningSquareClip.bound {B : ℕ → Op completedHilbert}
    (h : OpeningSquareClip c B θ R κ) (hκ : 0 ≤ κ)
    {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    let G := (Sq).bounded (closingColourExpSymbol R θ)
    ‖G (B n v) - B n (G v)‖ ≤ κ * ‖G v‖ := by
  intro G
  let z := G (B n v) - B n (G v)
  exact norm_le_of_inner_self (mul_nonneg hκ (norm_nonneg _))
    ((h n z v hv).trans_eq (mul_right_comm _ _ _))

/-- Only rows whose visible energy cap reaches the incident band
contribute. Disjointness preserves the small constant. -/
theorem opening_square_visible (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (lo hi : ℝ)
    (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (hK : ∀ j ∈ I, lo ≤ c.mass * (10^5 * r j) →
      OpeningSquareClip c (fun n => K n j) θ R κ)
    {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v)
    (hBand : (base c).F.energy.P (Icc lo hi) v = v) :
    let G := ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).bounded
      (closingColourExpSymbol R θ)
    let V := visibleSum c visible stage K I n
    ‖G (V v) - V (G v)‖ ≤ κ * ‖G v‖ := by
  intro G V
  let P (j : ℕ) := outerVisibleCarrierProjection completedSectors c visible j stage
  let w (j : ℕ) := G (K n j (P j v)) - K n j (G (P j v))
  have hComm (j : ℕ) (x : completedHilbert.E) : P j (G x) = G (P j x) := by
    let A := outerVisibleCarrierObservable c visible j stage
    have h := wickVertexDyadic_shellMultipliers_commute completedSectors A
      (relativeEntry_countSquareEnergy c.hbar) (indBB (measurableSet_singleton (1:ℝ)))
      (closingColourExpSymbol_borel R hθ)
    rw [boundedInd _ (measurableSet_singleton (1:ℝ))] at h
    exact DFunLike.congr_fun h.eq x
  have hP (j : ℕ) : IsStarProjection (P j) := visibleProjection_star c visible j stage
  have contract {Q : Op completedHilbert} (hq : IsStarProjection Q) (x : completedHilbert.E) :
      ‖Q x‖ ≤ ‖x‖ :=
    (Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hq.norm_le _))
  have hTerm (j : ℕ) (hj : j ∈ I) : ‖P j (w j)‖ ≤ κ * ‖P j (G v)‖ := by
    rw [hComm]
    refine (contract (hP j) _).trans ?_
    by_cases h : lo ≤ c.mass * (10^5 * r j)
    · exact (hK j hj h).bound hκ (visibleProjection_finiteCount c visible j stage hv)
    let E : Spectrum completedHilbert := (base c).F.energy
    let S := Iic (c.mass * (10^5 * r j))
    have hV : E.P (Icc lo hi) (P j v) = P j v :=
      (DFunLike.congr_fun (visible_energy_cut c visible j stage measurableSet_Icc).eq.symm v).trans
        (congrArg (P j) hBand)
    have hC : E.P S (P j v) = P j v := visible_energy_cap c visible j stage v
    have hDis : Icc lo hi ∩ S = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ a => h (a.1.1.trans a.2)
    have hz : P j v = 0 := by
      have hx : (E.P (Icc lo hi) * E.P S) (P j v) = P j v := by rw [mul_apply_eq_comp,hC,hV]
      rw [← E.inter _ _ measurableSet_Icc measurableSet_Iic,hDis] at hx
      exact hx.symm.trans ((lawZero E MeasurableSet.empty _).mp measure_empty)
    simp [w,hz]
  have hApart : Pairwise fun i j => P i * P j = 0 := fun _ _ hij =>
    outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hij
  have hOrth (a : ℕ → completedHilbert.E) : Pairwise fun i j => ⟪P i (a i),P j (a j)⟫_ℂ = 0 := by
    intro i j hij
    rw [← ContinuousLinearMap.adjoint_inner_right,(hP i).isSelfAdjoint.adjoint_eq]
    change ⟪a i,(P i * P j) (a j)⟫_ℂ = 0
    simp [hApart hij]
  have hSum : G (V v) - V (G v) = ∑ j ∈ I, P j (w j) := by
    simp only [V,visibleSum,sum_apply,mul_apply_eq_comp,map_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      change G (P j (K n j (P j v))) - P j (K n j (P j (G v))) = P j (w j)
      rw [hComm j v,← hComm,← map_sub]
  apply le_of_sq_le_sq _ (mul_nonneg hκ (norm_nonneg _))
  rw [hSum,norm_sum_sq _ I (hOrth w)]
  calc
    _ ≤ ∑ j ∈ I, (κ * ‖P j (G v)‖)^2 :=
      Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hTerm j hj) 2
    _ = κ^2 * ‖(∑ j ∈ I, P j) (G v)‖^2 := by
      rw [sum_apply,norm_sum_sq _ I (hOrth fun _ => G v)]
      simp only [mul_pow,Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (contract (disjointProjections_sum P hP hApart I) _) 2) (sq_nonneg _)

/-- Bound the commutator of the actual registered difference without
a count-dependent loss on the unbounded common part. -/
theorem opening_square_difference (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) {j : ℕ}
    (hRead : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let M := middle c visible stage j
      difference c visible stage T j v =
        M (A n j (M v) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0))
    (hA : OpeningSquareClip c (fun n => A n j) θ R κ)
    (hK : ∀ i, c.mass * (r j / 16) ≤ c.mass * (10^5 * r i) →
      OpeningSquareClip c (fun n => K n i) θ R κ) :
    let G := (Sq).bounded (closingColourExpSymbol R θ)
    let Z := difference c visible stage T j
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖G (Z v) - Z (G v)‖ ≤ 2 * κ * ‖G v‖ := by
  intro G Z n v hv
  let E : Spectrum completedHilbert := (base c).F.energy
  let M := middle c visible stage j
  let I := commonIndices c visible (c.mass * (16*r j))
  let V := visibleSum c visible stage K I n
  have hM : IsStarProjection M :=
    ⟨(middle_project c visible stage j).2,(middle_project c visible stage j).1⟩
  have hNorm (u : completedHilbert.E) : ‖M u‖ ≤ ‖u‖ :=
    (M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hM.norm_le _))
  have hComm (u : completedHilbert.E) : M (G u) = G (M u) := by
    let O := relativeEntry_countSquareEnergy c.hbar
    have read := O.spectral_bounded completedSectors (closingColourExpSymbol_borel R hθ)
    apply completedSectors.ext
    intro m
    filter_upwards [middle_wave c visible stage j m (G u),middle_wave c visible stage j m u,
      read m (M u),read m u] with k h₁ h₂ h₃ h₄
    rw [h₁,h₃,h₂,h₄]
    split <;> simp
  have hAction (u : completedHilbert.E) (hu : finiteCount (base c) n u) :
      Z u = M (A n j (M u) - V (M u)) := by
    have hUnit : E.P univ (M u) = M u := by rw [E.unit,one_apply_eq_self]
    have hSum := (common_hasSum visible stage K n MeasurableSet.univ
      (QG.Scalar.Integration.RegisteredSubtraction.middle_energy c visible stage j u)).tsum_eq
    change (∑' i, if visible ≤ i then commonTerm c visible stage K n i (E.P univ (M u)) else 0) =
      ∑ i ∈ I, commonTerm c visible stage K n i (E.P univ (M u)) at hSum
    rw [hUnit] at hSum
    rw [hRead n u hu,hSum]
    simp only [V,visibleSum,sum_apply,mul_apply_eq_comp,commonTerm,M]
  have hBand : E.P (band c j) (M v) = M v := by
    have hRight : M * E.P (band c j) = M := by
      have h : E.P (band c j) * E.P (band c j) = E.P (band c j) := by
        rw [← E.inter (band c j) (band c j) measurableSet_Icc measurableSet_Icc,inter_self]
      exact (mul_assoc _ (E.P (band c j)) _).trans (congrArg (_ * ·) h)
    have hLeft : E.P (band c j) * M = M := by
      simpa only [star_mul,(E.symm (band c j) measurableSet_Icc).star_eq,hM.isSelfAdjoint.star_eq]
        using congrArg star hRight
    exact DFunLike.congr_fun hLeft v
  have hvM := middle_count c visible stage j hv
  have hVis : ‖G (V (M v)) - V (G (M v))‖ ≤ κ * ‖G (M v)‖ :=
    opening_square_visible c visible stage K I _ _ hθ hκ (fun i _ => hK i) hvM hBand
  have hRaw := hA.bound hκ hvM
  have hFix : ‖G (M v)‖ ≤ ‖G v‖ := (congrArg norm (hComm v).symm).trans_le (hNorm _)
  rw [hAction v hv,hAction (G v) (opening_square_count hθ hv),← hComm,hComm v,
    ← map_sub M,map_sub G,sub_sub_sub_comm]
  exact (hNorm _).trans ((norm_sub_le _ _).trans ((add_le_add hRaw hVis).trans
    (by rw [← two_mul,← mul_assoc]; exact mul_le_mul_of_nonneg_left hFix (by positivity))))

end QG.Scalar.Dynamics.Einstein
