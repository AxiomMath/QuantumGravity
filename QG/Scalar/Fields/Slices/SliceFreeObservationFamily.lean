import QG.Scalar.Fields.Slices.PhysicalSliceDual
import QG.Canonical.RegularSlices
import QG.Scalar.Fields.Slices.CompactSliceSchwartz
import QG.Scalar.Fields.Slices.SlicePositionFamily
import QG.Scalar.Fields.Slices.SliceCompactLoad

/-! Ordinary dual norm continuity of the direct compact slice observation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff BoundedContinuousFunction ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private abbrev SpatialValue := Space3 →ᵇ ℝ

private def OrdinaryTimeContinuous (c : Constants) (I : Set ℝ) (F : ℝ → Label → ℝ) : Prop :=
  ∀ t ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[I] t, ∀ z,
    |F s z - F t z| ≤ ε * normAmp (amplitude c.hbar z)

private theorem ordinaryTimeContinuous_add {c : Constants} {I : Set ℝ} {F G : ℝ → Label → ℝ}
    (hF : OrdinaryTimeContinuous c I F) (hG : OrdinaryTimeContinuous c I G) :
    OrdinaryTimeContinuous c I (fun t z => F t z + G t z) := by
  intro t ht ε hε
  filter_upwards [hF t ht (ε/2) (half_pos hε), hG t ht (ε/2) (half_pos hε)] with s hs hs' z
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hs z) (hs' z)).trans_eq (by ring))

private theorem ordinaryTimeContinuous_sum {c : Constants} {I : Set ℝ} {ι : Type*}
    (s : Finset ι) {F : ι → ℝ → Label → ℝ}
    (hF : ∀ i ∈ s, OrdinaryTimeContinuous c I (F i)) :
    OrdinaryTimeContinuous c I (fun t z => ∑ i ∈ s, F i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t ht ε hε
    apply Eventually.of_forall
    intro v z
    simp only [Finset.sum_empty, sub_self, abs_zero]
    apply mul_nonneg hε.le
    rw [← ampLp_norm (amplitude_valid c.quantum z)]
    positivity
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ordinaryTimeContinuous_add (hF i (Finset.mem_insert_self ..))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem ordinaryTimeContinuous_congr {c : Constants} {I : Set ℝ} {F G : ℝ → Label → ℝ}
    (hF : OrdinaryTimeContinuous c I F) (h : ∀ t ∈ I, ∀ z, F t z = G t z) :
    OrdinaryTimeContinuous c I G := by
  intro t ht ε hε
  filter_upwards [hF t ht ε hε,self_mem_nhdsWithin] with s hs hsI z
  rw [← h s hsI, ← h t ht]
  exact hs z

private theorem ordinaryTimeContinuous_position {c : Constants}
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hI : IsOpen I)
    (hJ : CompleteSource g φ I J) (i : Component) {w : ScalarModel.Four → ℝ}
    (hw : ContDiffOn ℝ ∞ w (I ×ˢ univ)) (hz : ∀ p ∉ locus J, w p = 0) :
    OrdinaryTimeContinuous c I (fun t z => ∫ r, position (energyData c z) i r * w (t,r)) := by
  have hK : IsCompact (locus J) := hJ.1.1.union hJ.2.1
  have hW : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ I
    · have hp' : p ∈ I ×ˢ (univ : Set Space3) := ⟨hp,mem_univ _⟩
      exact (hw p hp').contDiffAt ((hI.prod isOpen_univ).mem_nhds hp')
    · have hpK : p ∈ (locus J)ᶜ := fun hp' => hp (hJ.2.2.2.1 (mem_image_of_mem Prod.fst hp'))
      have hN : ∀ᶠ q in 𝓝 p, q ∉ locus J := hK.isClosed.isOpen_compl.mem_nhds hpK
      have he : w =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := hN.mono hz
      exact contDiffAt_const.congr_of_eventuallyEq he
  let K := Prod.snd '' locus J
  have hKs : IsCompact K := hK.image continuous_snd
  have hzero (t : ℝ) (r : Space3) (hr : r ∉ K) : w (t,r) = 0 :=
    hz (t,r) (fun h => hr (mem_image_of_mem Prod.snd h))
  let v (t : ℝ) : Test := (HasCompactSupport.intro hKs (hzero t)).toSchwartzMap
    (hW.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun r : Space3 => (t,r))))
  have hv : Continuous v := continuous_compactSliceSchwartz hW hKs hzero
  exact fun t ht ε hε => slicePosition_test_continuous_norm c i hv.continuousOn ht hε

/-- The free part of the actual strong observation varies continuously in
the ordinary label dual along a jointly smooth stationary wait. -/
theorem strongSliceLoad_free_time_continuous {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ I J)
    (L : ℝ → FieldInput →L[ℝ] ℝ)
    (hL : ∀ t ∈ I, ∃ (hm : ∀ i j, Integrable (sliceWeight J t
        (fun r => massElement (liftMetric c (y t) (B.lift (y t)) r)) i j))
      (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c (y t) (B.lift (y t)) r)))),
      L t = strongSliceLoad B J t (fun r => massElement (liftMetric c (y t) (B.lift (y t)) r))
        hm hs (coordinates 2 (y t))) :
    ∀ t ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[I] t, ∀ z : Label,
      |L s (sliceLabelPhase c z,0) - L t (sliceLabelPhase c z,0)| ≤
        ε * normAmp (amplitude c.hbar z) := by
  let ρ (p : ScalarModel.Four) := massElement (liftMetric c (y p.1) (B.lift (y p.1)) p.2)
  let V (k : Axis) (p : ScalarModel.Four) := (B.lift (y p.1)).2.2 k p.2
  let M (i j : Index) (p : ScalarModel.Four) := J.1 p i j * ρ p
  let S (p : ScalarModel.Four) := J.2 p * ρ p
  have hρ : ContDiffOn ℝ ∞ ρ (I ×ˢ univ) := sliceDensity_contDiffOn B hfields hy
  have hM (i j : Index) : ContDiffOn ℝ ∞ (M i j) (I ×ˢ univ) := by
    let E : Tensor →L[ℝ] ℝ :=
      ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact (E.contDiff.comp (contDiff_infty.mpr hJ.1.2.1)).contDiffOn.mul hρ
  have hS : ContDiffOn ℝ ∞ S (I ×ˢ univ) :=
    (contDiff_infty.mpr hJ.2.2.1).contDiffOn.mul hρ
  have hmzero (i j : Index) (p : ScalarModel.Four) (hp : p ∉ locus J) : M i j p = 0 := by
    simp [M, (source_off_locus hp).1]
  have hszero (p : ScalarModel.Four) (hp : p ∉ locus J) : S p = 0 := by
    simp [S, (source_off_locus hp).2]
  let G (i j : Index) (k l : Axis) (b : ScalarModel.Four → ℝ) (t : ℝ) (z : Label) :=
    ∫ r, position (energyData c z) (tt k l) r * (c.kappa * (M i j (t,r) * b (t,r)))
  have hG (i j : Index) (k l : Axis) {b : ScalarModel.Four → ℝ} (hb : ContDiffOn ℝ ∞ b (I ×ˢ univ)) :
      OrdinaryTimeContinuous c I (G i j k l b) :=
    ordinaryTimeContinuous_position hI hJ _ (contDiffOn_const.mul ((hM i j).mul hb))
      (fun p hp => by rw [hmzero i j p hp, zero_mul, mul_zero])
  let GS (t : ℝ) (z : Label) := ∫ r, position (energyData c z) sc r * S (t,r)
  have hGS : OrdinaryTimeContinuous c I GS := ordinaryTimeContinuous_position hI hJ sc hS hszero
  let T (i j : Index) (t : ℝ) (z : Label) : ℝ :=
    Fin.cases
      (Fin.cases (∑ k, ∑ l, G 0 0 k l (fun p => V l p * V k p) t z)
        (fun a => ∑ l, G 0 a.succ a l (V l) t z))
      (fun a => Fin.cases (∑ l, G a.succ 0 a l (V l) t z)
        (fun b => G a.succ b.succ a b 1 t z)) i j
  have hT (i j : Index) : OrdinaryTimeContinuous c I (T i j) := by
    refine Fin.cases (motive := fun a => ∀ j : Index, OrdinaryTimeContinuous c I (T a j))
      (fun j => ?_) (fun a j => ?_) i j
    · refine Fin.cases (motive := fun b => OrdinaryTimeContinuous c I (T 0 b)) ?_ (fun b => ?_) j
      · exact ordinaryTimeContinuous_sum Finset.univ fun k _ =>
          ordinaryTimeContinuous_sum Finset.univ fun l _ =>
            hG 0 0 k l ((hfields.shift l).mul (hfields.shift k))
      · exact ordinaryTimeContinuous_sum Finset.univ fun l _ => hG 0 b.succ b l (hfields.shift l)
    · refine Fin.cases (motive := fun b => OrdinaryTimeContinuous c I (T a.succ b)) ?_ (fun b => ?_) j
      · exact ordinaryTimeContinuous_sum Finset.univ fun l _ => hG a.succ 0 a l (hfields.shift l)
      · exact hG a.succ b.succ a b contDiffOn_const
  have hsum := ordinaryTimeContinuous_add
    (ordinaryTimeContinuous_sum Finset.univ fun i _ =>
      ordinaryTimeContinuous_sum Finset.univ fun j _ => hT i j) hGS
  apply ordinaryTimeContinuous_congr hsum
  intro t ht z
  obtain ⟨hm,hs,he⟩ := hL t ht
  let q := coordinates 2 (y t)
  let p : FieldInput := (q,B.w q)
  have hV (j : Axis) (r : Space3) : sliceShift p j r = V j (t,r) := by
    change scalarValue r (slot (true,some j) (B.w q)) = (B.lift (y t)).2.2 j r
    rfl
  have hpair (i j : Index) (k l : Axis) (b : SpatialValue)
      (v : ScalarModel.Four → ℝ) (hb : ∀ r, b r = v (t,r)) :
      weightedValue _ (hm i j) (freeMetricTangent c (sliceLabelPhase c z) k l * b) =
        G i j k l v t z := by
    apply integral_congr_ae
    filter_upwards with r
    change M i j (t,r) * (freeMetricTangent c (sliceLabelPhase c z) k l r * b r) = _
    rw [freeMetricTangent_label, hb]
    ring
  have hM' (i j : Index) :
      weightedValue _ (hm i j) (freeAssembledTangent c p (sliceLabelPhase c z) i j) = T i j t z := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp only [freeAssembledTangent, Fin.cases_zero, freeShiftTangent, Finset.sum_mul, map_sum,
        mul_assoc, T]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        hpair 0 0 k l (sliceShift p l * sliceShift p k) (fun q => V l q * V k q)
          (fun r => by
            change sliceShift p l r * sliceShift p k r = _
            rw [hV, hV])
    · simp only [freeAssembledTangent, Fin.cases_zero, Fin.cases_succ, freeShiftTangent, map_sum, T]
      exact Finset.sum_congr rfl fun l _ => hpair _ _ _ l _ _ (hV l)
    · simp only [freeAssembledTangent, Fin.cases_zero, Fin.cases_succ, freeShiftTangent, map_sum, T]
      exact Finset.sum_congr rfl fun l _ => hpair _ _ _ l _ _ (hV l)
    · simpa only [freeAssembledTangent, Fin.cases_succ, mul_one, T] using
        hpair _ _ _ _ 1 1 (fun _ => rfl)
  have hscalar :
      weightedValue _ hs (strongReadingScalar (sliceLabelPhase c z)) = GS t z := by
    apply integral_congr_ae
    filter_upwards with r
    change S (t,r) * strongReadingScalar (coordinates 2 (energyData c z)) r = _
    rw [strongReadingScalar_eq (Canonical.CarrierLabels.smoothLabels c z), mul_comm]
  rw [he, strongSliceLoad_free_eq]
  exact (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hM' i j) hscalar).symm

end QG.Scalar.Fields
