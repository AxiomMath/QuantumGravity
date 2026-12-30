import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedColumn

/-! The original packed coefficient norm equals the full polygon row norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonPackedNorm

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonColumn
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Scalar.Scattering (sectorInner_diag_re sectorInner_diag_nonneg fock_sector_diagonal_hasSum)

open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} [SFinite μ]
  {shape : Shape41 → Order} (A : Chart s μ shape)
  {c : Constants} (x : Realized c) (z : QG.ScalarModel.BH.IdleLaw.Slot)
  (v : PhysicalPolygonRead.Base → x.H.E)

def branchSet (odd : Bool) : Set PhysicalPolygonRead.Base :=
  {q | A.armAt q.2.2.2 = arm z ∧ A.oddShape q.2.2.2 = odd}

private def branchTotal (odd : Bool) (n : ℕ) : ℝ≥0∞ :=
  ∑ σ, ∫⁻ p, ENNReal.ofReal (‖polygonCoefficient A c odd n z v σ p‖^2) ∂rowProduct A odd n

private def residualTotal (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ p : PhysicalPolygonRead.Base × Shell n, residualSpinMass n v p.1 p.2
    ∂(polygonMeasure μ).prod volume

section Norm

variable
  (hJoint : ∀ n j, AEMeasurable
    (fun p : PhysicalPolygonRead.Base × Shell n => x.F.wave n (v p.1) p.2 j)
    ((polygonMeasure μ).prod volume))
  (hSource : ∀ᵐ q ∂polygonMeasure μ, v q ≠ 0 →
    A.armAt q.2.2.2 = arm z ∧ A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hSet : ∀ odd, MeasurableSet (branchSet A z odd))
  (hRows : ∀ odd n σ, AEMeasurable (polygonCoefficient A c odd n z v σ) (rowProduct A odd n))

include hJoint

omit [SFinite μ] in
private theorem residual_aemeasurable (n : ℕ) :
    AEMeasurable (fun p : PhysicalPolygonRead.Base × Shell n => residualSpinMass n v p.1 p.2)
      ((polygonMeasure μ).prod volume) :=
  Finset.aemeasurable_fun_sum _ (fun j _ => ((hJoint n j).norm.pow_const 2).ennreal_ofReal)

include hSource hSet hRows in
private theorem branchTotal_eq (odd : Bool) (n : ℕ) :
    branchTotal A x z v odd n = ∫⁻ p : PhysicalPolygonRead.Base × Shell n,
      ((branchSet A z odd) ×ˢ (Set.univ : Set (Shell n))).indicator
        (fun p => residualSpinMass n v p.1 p.2) p ∂(polygonMeasure μ).prod volume := by
  let : SFinite (polygonMeasure μ) := by unfold polygonMeasure; infer_instance
  have hmem := (hSet odd).prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Shell n)))
  have hm := (residual_aemeasurable x v hJoint n).indicator hmem
  rw [lintegral_prod_symm _ hm, branchTotal,
    polygonCoefficient_branch_lintegral A odd n z v (hRows odd n)
      (hSource.mono fun _ h hv => (h hv).2)]
  simp only [branchSet, Set.indicator_apply, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]

include hSource hSet hRows in
private theorem branchTotal_add (n : ℕ) :
    branchTotal A x z v false n + branchTotal A x z v true n = residualTotal (μ := μ) x v n := by
  rw [branchTotal_eq A x z v hJoint hSource hSet hRows false n,
    branchTotal_eq A x z v hJoint hSource hSet hRows true n, residualTotal,
    ← lintegral_add_left' ((residual_aemeasurable x v hJoint n).indicator
      ((hSet false).prod MeasurableSet.univ))]
  apply lintegral_congr_ae
  let : SFinite (polygonMeasure μ) := by unfold polygonMeasure; infer_instance
  have hz : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul, fockSections] using (fockSections x).wave_smul n (0 : ℂ) (0 : x.H.E)
  have hq : ∀ᵐ p : PhysicalPolygonRead.Base × Shell n ∂(polygonMeasure μ).prod volume,
      v p.1 ≠ 0 → A.armAt p.1.2.2.2 = arm z :=
    Measure.quasiMeasurePreserving_fst.ae (hSource.mono fun _ h hv => (h hv).1)
  have hk := (Measure.quasiMeasurePreserving_snd
      (μ := polygonMeasure μ) (ν := (volume : Measure (Shell n)))).ae hz
  filter_upwards [hq, hk] with p hp h0
  by_cases hv : v p.1 = 0
  · simp [residualSpinMass, hv, h0, Set.indicator_apply]
  · have hA := hp hv
    cases hpar : A.oddShape p.1.2.2.2 <;>
      simp [branchSet, hA, hpar]

omit [SFinite μ] in
private theorem residualTotal_eq (n : ℕ) :
    residualTotal (μ := μ) x v n =
      ∫⁻ q, ENNReal.ofReal (sectorInner (x.F.wave n (v q)) (x.F.wave n (v q))).re
        ∂polygonMeasure μ := by
  rw [residualTotal, lintegral_prod _ (residual_aemeasurable x v hJoint n)]
  apply lintegral_congr
  intro q
  simp only [residualSpinMass, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [sectorInner_diag_re, ofReal_integral_eq_lintegral_ofReal]
  · exact integrable_finsetSum _ fun j _ => ((x.F.valid n (v q)).1 j).integrable_norm_pow (by decide)
  · exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [SFinite μ] in
private theorem residualTotal_tsum_eq :
    (∑' n, residualTotal (μ := μ) x v n) = ∫⁻ q, ENNReal.ofReal (‖v q‖^2) ∂polygonMeasure μ := by
  have hm n : AEMeasurable
      (fun q => ENNReal.ofReal (sectorInner (x.F.wave n (v q)) (x.F.wave n (v q))).re)
      (polygonMeasure μ) := by
    apply ((residual_aemeasurable x v hJoint n).lintegral_prod_right').congr
    exact ae_of_all _ fun q => by
      simp only [residualSpinMass, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      rw [sectorInner_diag_re, ofReal_integral_eq_lintegral_ofReal]
      · exact integrable_finsetSum _ fun j _ => ((x.F.valid n (v q)).1 j).integrable_norm_pow (by decide)
      · exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [residualTotal_eq x v hJoint]
  rw [← lintegral_tsum hm]
  apply lintegral_congr
  intro q
  have hq := fock_sector_diagonal_hasSum x.F (v q)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sectorInner_diag_nonneg _) hq.summable, hq.tsum_eq]


include hSource hSet hRows in
/-- A square-integrable packed residual section has the same total mass
after attaching the literal TT polarization and the complete scalar fiber. -/
theorem packed_rowMass_hasSum {K : Hilbert} (V : K.E → PhysicalPolygonRead.Base → x.H.E)
    (u : K.E) (hV : V u = v)
    (hv : MemLp v 2 (polygonMeasure μ))
    (hNorm : ∫ q, ‖v q‖^2 ∂polygonMeasure μ = ‖u‖^2) :
    HasSum (fun n => rowMass A x z V false n u + rowMass A x z V true n u) (‖u‖^2) := by
  have htotal : (∑' n, residualTotal (μ := μ) x v n) = ENNReal.ofReal (‖u‖^2) := by
    rw [residualTotal_tsum_eq x v hJoint,
      ← ofReal_integral_eq_lintegral_ofReal (hv.integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
        (ae_of_all _ fun _ => sq_nonneg _), hNorm]
  have hfin : (∑' n, residualTotal (μ := μ) x v n) ≠ ⊤ := htotal.trans_ne ENNReal.ofReal_ne_top
  have hn n := ENNReal.ne_top_of_tsum_ne_top hfin n
  have hb (odd : Bool) (n : ℕ) : branchTotal A x z v odd n ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hn n)
    cases odd with
    | false =>
      rw [← branchTotal_add A x z v hJoint hSource hSet hRows n]
      exact le_self_add
    | true =>
      rw [← branchTotal_add A x z v hJoint hSource hSet hRows n]
      exact le_add_self
  have hr (odd : Bool) (n : ℕ) : rowMass A x z V odd n u = (branchTotal A x z v odd n).toReal := by
    unfold branchTotal
    rw [ENNReal.toReal_sum]
    · unfold rowMass
      rw [hV]
    · intro σ hσ
      apply ne_top_of_le_ne_top (hb odd n)
      exact Finset.single_le_sum (f := fun σ =>
        ∫⁻ p, ENNReal.ofReal (‖polygonCoefficient A c odd n z v σ p‖^2) ∂rowProduct A odd n)
        (fun _ _ => zero_le) hσ
  have hres n :
      rowMass A x z V false n u + rowMass A x z V true n u = (residualTotal (μ := μ) x v n).toReal := by
    rw [hr, hr, ← ENNReal.toReal_add (hb false n) (hb true n),
      branchTotal_add A x z v hJoint hSource hSet hRows n]
  have ht : (∑' n, (residualTotal (μ := μ) x v n).toReal) = ‖u‖^2 := by
    rw [← ENNReal.tsum_toReal_eq hn, htotal, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [← ht]
  exact (ENNReal.hasSum_toReal hfin).congr_fun hres

end Norm

section Installation

variable {K : Hilbert} (V : K.E → PhysicalPolygonRead.Base → x.H.E)
  (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
  (hOrdered : ∀ odd n u, OrderedCarrier (admitted odd n)
    (fun q σ => orderedRaw A c odd n (polygonCoefficient A c odd n z (V u) σ) q))
  (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
  (hRows : ∀ odd n u σ,
    AEMeasurable (polygonCoefficient A c odd n z (V u) σ) (rowProduct A odd n))
  (hApart : ∀ u N, ∀ᵐ p ∂volume, ∀ σ,
    shiftedSectors (branch A x z V false u) N p σ = 0 ∨
      shiftedSectors (branch A x z V true u) N p σ = 0)
  (hJoint : ∀ u n j, AEMeasurable
    (fun p : PhysicalPolygonRead.Base × Shell n => x.F.wave n (V u p.1) p.2 j)
    ((polygonMeasure μ).prod volume))
  (hSource : ∀ u, ∀ᵐ q ∂polygonMeasure μ, V u q ≠ 0 →
    A.armAt q.2.2.2 = arm z ∧ A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hSet : ∀ odd, MeasurableSet (branchSet A z odd))
  (hLp : ∀ u, MemLp (V u) 2 (polygonMeasure μ))
  (hReadNorm : ∀ u, ∫ q, ‖V u q‖^2 ∂polygonMeasure μ = ‖u‖^2)
  (hAdd : ∀ N u w, total A x z V N (u+w) =ᵐ[volume] total A x z V N u + total A x z V N w)
  (hSmul : ∀ N (a : ℂ) u, total A x z V N (a • u) =ᵐ[volume] a • total A x z V N u)

/-- Install the actual normalized packed section with the literal
polarization and scalar profile on both physical occupation branches. -/
def putOfResidual : K.E →ₗᵢ[ℂ] x.H.E :=
  put A x z V admitted hOrdered hJ hRows hApart
    (fun u => packed_rowMass_hasSum A x z (V u) (hJoint u) (hSource u) hSet
      (fun odd n σ => hRows odd n u σ) V u rfl (hLp u) (hReadNorm u)) hAdd hSmul

theorem putOfResidual_wave (N : ℕ) (u : K.E) :
    x.F.wave N (putOfResidual A x z V admitted hOrdered hJ hRows hApart
      hJoint hSource hSet hLp hReadNorm hAdd hSmul u) =ᵐ[volume] total A x z V N u :=
  put_wave A x z V admitted hOrdered hJ hRows hApart _ hAdd hSmul N u

end Installation

end QG.Scalar.Microscopic.PhysicalPolygonPackedNorm
