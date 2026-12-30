import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl

/-! The physical selected occupation cut truncates the coherent
scaling to a polynomial, preserving the full remainder factor. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator

open private modeInclusion modeInclusion_coherent_finite occupationProduct occupationCoefficient
  remainderCoherent visitRemainder from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickOccupationIndex from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupationCut from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private hitColumns from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} (S : Sectors H) {d : ℕ} (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private def hit_coherent_column (a : Occupation d) (b : Fin d →₀ ℂ) (r : QG.Scalar.Microscopic.RemainderAmplitude e) : H.E :=
  modeInclusion e he ho S (wickOccupationIndex a)
    (occupationProduct b (wickOccupationIndex a) • remainderCoherent e S r)

private theorem hit_coherent_adjoint (a : Occupation d) (b : Fin d →₀ ℂ) (r : QG.Scalar.Microscopic.RemainderAmplitude e) :
    (countMiddleEmbedding (hitColumns S e he ho) a).adjoint (QG.Scalar.Microscopic.physicalCoherent e S (b,r)) =
      occupationProduct b (wickOccupationIndex a) • remainderCoherent e S r := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  let v : (visitRemainder e S).E := w
  exact (modeInclusion_coherent_finite e he ho S b r (wickOccupationIndex a) v).trans
    (inner_smul_right v (remainderCoherent e S r) (occupationProduct b (wickOccupationIndex a))).symm

private theorem hit_product_scale (z : ℂ) (a : Occupation d) (b : Fin d →₀ ℂ) :
    occupationProduct (z • b) (wickOccupationIndex a) = z^(level a) * occupationProduct b (wickOccupationIndex a) := by
  unfold occupationProduct
  rw [Finsupp.prod_fintype, Finsupp.prod_fintype]
  · change (∏ i, occupationCoefficient (z * b i) (a i)) = z^(level a) * ∏ i, occupationCoefficient (b i) (a i)
    simp only [occupationCoefficient,mul_pow,mul_div_assoc]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,level]
  · intro i
    simp [occupationCoefficient]
  · intro i
    simp [occupationCoefficient]

/-- The degree `j` coefficient of the physical coherent vector when all
selected amplitudes are scaled by one complex parameter. -/
def newtonHitOccupationDegree (j : ℕ) (b : Fin d →₀ ℂ) (r : QG.Scalar.Microscopic.RemainderAmplitude e) : H.E :=
  ∑ a ∈ (countMiddleOccupations (n := d) j).filter (fun a => level a = j),
    hit_coherent_column S e he ho a b r

/-- Scaling the selected modes of a coherent vector and applying the
selected occupation cut gives exactly the corresponding finite polynomial. -/
theorem newton_hit_occupation_cut_coherent_scale (k : ℕ) (b : Fin d →₀ ℂ)
    (r : QG.Scalar.Microscopic.RemainderAmplitude e) (z : ℂ) :
    newton_hit_occupation_cut S e he ho k (QG.Scalar.Microscopic.physicalCoherent e S (z • b,r)) =
      ∑ j ∈ Finset.range (k+1), z^j • newtonHitOccupationDegree S e he ho j b r := by
  have hColumn (a : Occupation d) :
      hit_coherent_column S e he ho a (z • b) r = z^(level a) • hit_coherent_column S e he ho a b r := by
    rw [hit_coherent_column, hit_coherent_column, hit_product_scale, mul_smul, map_smul]
  have hRange (a : Occupation d) (ha : a ∈ countMiddleOccupations k) :
      level a ∈ Finset.range (k+1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_countMiddleOccupations k a).mp ha))
  have hFiber (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      (countMiddleOccupations (n := d) k).filter (fun a => level a = j) =
        (countMiddleOccupations j).filter (fun a => level a = j) := by
    ext a
    simp only [Finset.mem_filter,mem_countMiddleOccupations]
    have hj' := Finset.mem_range.mp hj
    omega
  calc
    _ = ∑ a ∈ countMiddleOccupations k, z^(level a) • hit_coherent_column S e he ho a b r := by
      simp only [newton_hit_occupation_cut,wickOccupationCut,sum_apply,ContinuousLinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro a _
      change (hitColumns S e he ho).V a
        ((countMiddleEmbedding (hitColumns S e he ho) a).adjoint (QG.Scalar.Microscopic.physicalCoherent e S (z • b,r))) = _
      rw [hit_coherent_adjoint]
      exact hColumn a
    _ = ∑ j ∈ Finset.range (k+1), ∑ a ∈ (countMiddleOccupations k).filter (fun a => level a = j),
          z^(level a) • hit_coherent_column S e he ho a b r :=
      (Finset.sum_fiberwise_of_maps_to hRange _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hFiber j hj,newtonHitOccupationDegree,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]

end QG.Scalar.Laboratory
