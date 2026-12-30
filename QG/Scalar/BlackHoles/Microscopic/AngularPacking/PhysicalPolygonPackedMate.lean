import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalQuantitativeShapes
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram

/-! The physical mate on the actual packed polygon slot. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonPackedMate

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening polygonMeasure)
open QG.Canonical.PolygonView
open PhysicalPolygonRead (Coefficients Insertion IsOccupied chart_factor_pos coordinatesOnly jacobianWeight orderedWave
  orderedMomentumEq_of_rows)
open PhysicalPolygonEmbeddingAssembly (PackedMate PackedWave)
open PhysicalPolygonMate (PackedSupport ReducingSlots ReflectedOffPatch packed_mate
  packedOrdered_of_wave reflectedOffPatch_of_quasiMeasurePreserving)
open QG.Scalar.Binding.RowMate (mateOp)
open QG.Scalar.Binding (vacancyFock_wave_mate)
open private shellNeg_preserving reflect_involutive wave_mate_ordered from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate
open private coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private theorem axisZero_null : (volume : Measure Shape41) {y | y 0 = 0} = 0 := by
  let S (i : Fin 41) : Set ℝ := if i = 0 then {0} else univ
  have h : {y : Shape41 | y 0 = 0} = Set.pi univ S := by
    ext y
    constructor
    · intro hy i _
      by_cases hi : i = 0
      · subst i
        simpa only [S, ite_true, mem_singleton_iff] using (show y 0 = 0 from hy)
      · simp [S, hi]
    · intro hy
      change y 0 = 0
      simpa only [S, ite_true, mem_singleton_iff] using hy 0 (Set.mem_univ 0)
  rw [h, volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 41))
  simp [S]

/-- The actual mirror agrees with negation away from a Lebesgue-null
coordinate hyperplane. -/
theorem mirror_ae_neg : PhysicalPolygonMirror.mirror =ᵐ[(volume : Measure Shape41)] Neg.neg := by
  have h : ∀ᵐ y : Shape41 ∂volume, y 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using axisZero_null
  exact h.mono fun _ hy => PhysicalPolygonMirror.mirror_eq_neg hy

/-- Full Lebesgue preservation of the original shape mirror, including
its chosen extension away from the paired open patches. -/
theorem mirror_volume : MeasurePreserving PhysicalPolygonMirror.mirror
    (volume : Measure Shape41) volume :=
  ⟨PhysicalPolygonMirror.mirror_measurable,
    (Measure.map_congr mirror_ae_neg).trans (Measure.measurePreserving_neg volume).map_eq⟩

section Quantitative

open PhysicalShapeDemand (LiveKey Label)
open PhysicalShapeGrid (Grid)
open PhysicalPolygonArmPatches (Allocation)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {j copies : ℕ} {U V : Set Shape41} {ρ : ℝ}
  {h : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val}
  {K : ∀ l : LiveKey B j, PackedRadialKeys l.val.val} [Countable (LiveKey B j)]

/-- On the quantitative allocation the chart uses that exact full-space
mirror on its original shape coordinates. -/
theorem quantitative_mirror_volume (G : Grid U ρ (Label copies h K))
    (T : Allocation (Fin copies × LiveKey B j) V)
    (hU : U ⊆ PhysicalPolygonPoles.positivePatch) (hV : V ⊆ PhysicalPolygonPoles.positivePatch)
    (hUV : Disjoint U V) {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies)
    (l : LiveKey B j) (hw : PhysicalPolygonRows.Windows l.val.val) :
    MeasurePreserving (PhysicalQuantitativeShapes.chart G T hU hV hUV hμ q l hw).mirror
      (volume : Measure Shape41) volume := mirror_volume

end Quantitative

section Packed

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}

/-- The measured base transformation keeps the frame and carrier energy,
reverses the carrier momentum and acts by the chart shape mirror. -/
def reflectBase (mirror : Shape41 → Shape41) (q : PhysicalPolygonRead.Base) : PhysicalPolygonRead.Base :=
  (q.1, -q.2.1, q.2.2.1, mirror q.2.2.2)

private theorem reflectBase_preserving
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume) :
    MeasurePreserving (reflectBase P.polygonChart.mirror) (polygonMeasure P.frame.μ)
      (polygonMeasure P.frame.μ) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact (MeasurePreserving.id P.frame.μ).prod
    ((Measure.measurePreserving_neg (volume : Measure Space3)).prod
      ((MeasurePreserving.id (volume : Measure ℝ)).prod hm))

private theorem reflectBase_involutive : Function.Involutive (reflectBase P.polygonChart.mirror) := by
  rintro ⟨g,k,ζ,y⟩
  simp only [reflectBase, neg_neg, P.polygonChart.reflection y]

private theorem coefficients_memLp
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (V : Coefficients P) :
    MemLp (fun q => mate x (V (reflectBase P.polygonChart.mirror q))) 2 (polygonMeasure P.frame.μ) :=
  (mateOp x.θ.boundary.symmetry).comp_memLp'
    ((Lp.memLp V).comp_measurePreserving (reflectBase_preserving hm))

/-- The actual (L^2) residual coefficient after physical mate and base
reflection, constructed before any claim of packed-slot membership. -/
def reflectedCoefficient
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (V : Coefficients P) : Coefficients P :=
  (coefficients_memLp hm V).toLp _

/-- At the reflected base point, the transformed coefficient has the
physical mate of the original residual value almost everywhere. -/
theorem reflectedCoefficient_reflect_ae
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (V : Coefficients P) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ,
      reflectedCoefficient hm V (reflectBase P.polygonChart.mirror q) = mate x (V q) := by
  have h := (reflectBase_preserving hm).quasiMeasurePreserving.ae
    (MemLp.coeFn_toLp (coefficients_memLp hm V))
  filter_upwards [h] with q hq
  exact hq.trans (congrArg (fun p => mate x (V p)) (reflectBase_involutive q))

/-- Ordinary packed support supplies the off-patch part of the canonical
mate on a chart with this actual mirror. -/
theorem reflectedOffPatch_of_physicalMirror (D : Insertion P)
    (hSupport : PackedSupport D) (hMirror : P.polygonChart.mirror = PhysicalPolygonMirror.mirror) :
    ReflectedOffPatch D := by
  apply reflectedOffPatch_of_quasiMeasurePreserving D hSupport
  rw [hMirror]
  exact mirror_volume.quasiMeasurePreserving

private theorem occupied_neg (A : QG.Canonical.PolygonView.Chart s P.frame.μ P.image) {n : ℕ}
    {k : Shell n} {σ : Spins n} (h : Occupied A c k σ) : Occupied A c (-k) σ := by
  obtain ⟨i,l,a,ha,hTT,hScalar,hClock⟩ := h
  refine ⟨i,l,reflect A.mirror a,(A.reflected _ _ ha).1,?_,?_,?_⟩
  · intro j
    exact ⟨(hTT j).1, by
      rw [PhysicalPolygonMate.momenta_reflect A ha]
      change c.length • (-k (i j)) = -((A.momenta a).1 j)
      rw [smul_neg, (hTT j).2]⟩
  · cases l with
    | none => change -a.scalar = 0; rw [hScalar, neg_zero]
    | some l =>
        refine ⟨hScalar.1, ?_⟩
        change c.length • (-k l) = -a.scalar
        rw [smul_neg, hScalar.2]
  · have he : clockParticles c (r s.1) (-k) σ = clockParticles c (r s.1) k σ := by
      unfold clockParticles
      exact Finset.filter_congr (fun j _ => by simp only [Pi.neg_apply, frequency, norm_neg])
    rw [he]
    exact hClock

private theorem occupied_mate {v : x.H.E} (h : IsOccupied P.polygonChart v) :
    IsOccupied P.polygonChart (mate x v) :=
  PhysicalPolygonInstalledGram.supported_mate (fun _ _ _ h => by
    simpa only [neg_neg] using occupied_neg P.polygonChart h) h


/-- Membership of the reflected residual coefficient identifies its
literal packed put with the physical mate. The comparison uses the
signed Fock wave and the existing occupied ordered chart identity. -/
theorem slotInsertion_mate_of_reflected_read (D : Insertion P)
    (hPacked : PackedWave D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (z : Slot) (u v : (D.space z).E)
    (hRead : D.read z v = reflectedCoefficient hm (D.read z u)) :
    D.slotInsertion z v = mate x (D.slotInsertion z u) := by
  let A := P.polygonChart
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  apply PhysicalPolygonReconstruction.determines A _ _ (hPacked.occupied z v)
    (occupied_mate (hPacked.occupied z u))
  apply orderedMomentumEq_of_rows A
  intro odd
  have hTarget := (ae_restrict_iff' (A.measurableDomain odd)).mpr (hPacked.ordered odd z v)
  have hTarget := (ae_restrict_iff' (A.measurableDomain odd)).mp
    ((PhysicalPolygonMate.reflect_rows A odd).quasiMeasurePreserving.ae hTarget)
  have hWave := ae_all_iff.mpr (wave_mate_ordered hJ (D.slotInsertion z u) odd)
  have hDen := (ae_restrict_iff' (A.measurableDomain odd)).mp
    (PhysicalPolygonMate.density_reflect_ae A odd (hJ odd))
  have hCoef := reflectedCoefficient_reflect_ae hm (D.read z u)
  rw [← hRead] at hCoef
  have hCoef := (coordinates_qmp (μ := P.frame.μ) odd).ae hCoef
  have hRows : ∀ᵐ a ∂rows P.frame.μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        orderedWave odd n (D.slotInsertion z v) (A.momenta (reflect A.mirror a)) (-k) j τ =
          orderedWave odd n (mate x (D.slotInsertion z u)) (A.momenta (reflect A.mirror a)) (-k) j τ := by
    filter_upwards [hTarget, hPacked.ordered odd z u, hWave, hDen, hCoef]
      with a hTarget hSource hWave hDen hCoef hd n
    have hReflect := A.reflected odd a hd
    have hTarget := (shellNeg_preserving n).quasiMeasurePreserving.ae (hTarget hd n)
    have hRes := (shellNeg_preserving n).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F x.θ.boundary.symmetry (D.read z u (coordinatesOnly a)) n)
    filter_upwards [hTarget, hSource hd n, hWave n hd, hRes] with k hTarget hSource hWave hRes j τ
    have ht := hTarget j τ
    have hs := congrArg conj (hSource j τ)
    have hc : D.read z v (coordinatesOnly (reflect A.mirror a)) =
        mate x (D.read z u (coordinatesOnly a)) := hCoef
    have hr : x.F.wave n (mate x (D.read z u (coordinatesOnly a))) (-k) j =
        conj (x.F.wave n (D.read z u (coordinatesOnly a)) k j) := by
      exact (congrFun hRes j).trans (by simp [QG.Boson.mateSector])
    rw [PhysicalPolygonMate.factor_reflect_of_density A hd (hDen hd),
      PhysicalPolygonMate.profile_reflect A hd,
      show P.polygonChart.armAt (reflect A.mirror a).shape = A.armAt a.shape from hReflect.2.2,
      hc, hr] at ht
    apply (smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A hd n).ne')
    rw [hWave j τ]
    change A.factor c odd n a •
        orderedWave odd n (D.slotInsertion z v) (P.polygonChart.momenta (reflect A.mirror a)) (-k) j τ =
      A.factor c odd n a • conj (orderedWave odd n (D.slotInsertion z u) (P.polygonChart.momenta a) k j τ)
    rw [ht]
    change (if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • conj (x.F.wave n (D.read z u (coordinatesOnly a)) k j) else 0) =
      P.polygonChart.factor c odd n a •
        conj (orderedWave odd n (D.slotInsertion z u) (P.polygonChart.momenta a) k j τ)
    by_cases harm : P.polygonChart.armAt a.shape = arm z
    · simpa only [ite_eq_left harm, Complex.real_smul, map_mul, Complex.conj_ofReal] using hs.symm
    · simpa only [ite_eq_right harm, map_zero, Complex.real_smul, map_mul,
        Complex.conj_ofReal] using hs.symm
  have hRows := (ae_restrict_iff' (A.measurableDomain odd)).mpr hRows
  have hRows := (ae_restrict_iff' (A.measurableDomain odd)).mp
    ((PhysicalPolygonMate.reflect_rows A odd).quasiMeasurePreserving.ae hRows)
  filter_upwards [hRows] with a ha hd n
  have hk := (shellNeg_preserving n).quasiMeasurePreserving.ae (ha hd n)
  simpa only [reflect_involutive A a, neg_neg] using hk

/-- Closure of the actual packed reads under the constructed reflected
coefficient makes every literal slot put range invariant under mate. -/
theorem reducingSlots_of_reflected_read (D : Insertion P) (hPacked : PackedWave D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (hRead : ∀ z u, reflectedCoefficient hm (D.read z u) ∈ range (D.read z)) :
    ReducingSlots D := by
  intro z
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hRead z u
  exact ⟨v, slotInsertion_mate_of_reflected_read D hPacked hJ hm z u v hv⟩

/-- The exact canonical `PackedMate` for the original packed insertion.
The remaining coefficient hypothesis is literal range membership of an
independently constructed reflected read. -/
theorem packedMate_of_reflected_read (D : Insertion P) (hPacked : PackedWave D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hSupport : PackedSupport D)
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (hRead : ∀ z u, reflectedCoefficient hm (D.read z u) ∈ range (D.read z)) :
    PackedMate D :=
  packed_mate D (packedOrdered_of_wave D hPacked) (reducingSlots_of_reflected_read D hPacked hJ hm hRead)
    hJ hSupport (reflectedOffPatch_of_quasiMeasurePreserving D hSupport hm.quasiMeasurePreserving)

end Packed


section ForwardShapes

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  {A : QG.Canonical.PolygonView.Chart s μ shape}

private theorem timeReverse_ne_sum {ι : Type*} [Fintype ι] (F : ι → Shape41 → ℂ) (k : ι)
    (hm : MeasurePreserving A.mirror (volume : Measure Shape41) volume)
    (hCont : Continuous (F k)) (hUnit : (∫ y, ‖F k y‖ ^ 2) = 1)
    (hMate : ∀ i, A.mateOrthogonal (F i) (F k)) (b : ι → ℂ) :
    ¬ (A.timeReverse (F k) =ᵐ[(volume : Measure Shape41)] fun y => ∑ i, b i * F i y) := by
  let T := A.timeReverse (F k)
  have hNorm : (∫ y, ‖T y‖ ^ 2) = 1 := by
    change (∫ y, ‖conj (F k (A.mirror y))‖ ^ 2) = 1
    simp only [Complex.norm_conj]
    let G : Shape41 → ℝ := fun y => ‖F k y‖ ^ 2
    have hG : Continuous G := hCont.norm.pow 2
    calc
      _ = ∫ y, G y ∂Measure.map A.mirror volume :=
        (integral_map hm.measurable.aemeasurable hG.aestronglyMeasurable).symm
      _ = 1 := by rw [hm.map_eq]; exact hUnit
  have hSelf : (∫ y, conj (T y) * T y) = 1 := by
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [integral_complex_ofReal, hNorm, Complex.ofReal_one]
  intro h
  have hSum : (fun y => conj (T y) * T y) =ᵐ[(volume : Measure Shape41)]
      fun y => ∑ i, conj (b i) * (conj (F i y) * T y) := by
    filter_upwards [h] with y hy
    rw [show T y = ∑ i, b i * F i y from hy, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, mul_assoc]
  have hz : (∫ y, (∑ i, conj (b i) * (conj (F i y) * T y))) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hMate i).1.const_mul _)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, (hMate i).2, mul_zero]
  exact one_ne_zero (hSelf.symm.trans ((integral_congr_ae hSum).trans hz))

/-- A reflected live basis wave cannot be expressed using only the
forward live shapes on its arm, even up to Lebesgue-null sets. -/
theorem live_timeReverse_ne_forward_sum {p : Packed s} (M : Shapes A p)
    (hm : MeasurePreserving A.mirror (volume : Measure Shape41) volume)
    (a : Fin 2) (e : QG.Canonical.PartnerFrame.Signs) (j : Fin p.bins) (l : Fin (p.size j))
    (b : QG.Canonical.PartnerFrame.Signs × (Σ k, Fin (p.size k)) → ℂ) :
    ¬ (A.timeReverse (M.live a e j l) =ᵐ[(volume : Measure Shape41)]
      fun y => ∑ i, b i * M.live a i.1 i.2.1 i.2.2 y) :=
  timeReverse_ne_sum (fun i : QG.Canonical.PartnerFrame.Signs × (Σ k, Fin (p.size k)) =>
      M.live a i.1 i.2.1 i.2.2) (e,⟨j,l⟩) hm ((M.liveLaw a e j l).1 0).continuous
    (M.liveLaw a e j l).2.1 (fun i => M.liveMateOrthogonal a i.1 e i.2.1 i.2.2 j l) b

/-- For a fixed spent date the same obstruction holds for the full
forward sign family of that slot. -/
theorem spent_timeReverse_ne_forward_sum {p : Packed s} (M : Shapes A p)
    (hm : MeasurePreserving A.mirror (volume : Measure Shape41) volume)
    (a : Fin 3) (e : QG.Canonical.PartnerFrame.Signs) (t : Option ℕ) (b : QG.Canonical.PartnerFrame.Signs → ℂ) :
    ¬ (A.timeReverse (M.spent a e t) =ᵐ[(volume : Measure Shape41)]
      fun y => ∑ i, b i * M.spent a i t y) :=
  timeReverse_ne_sum (fun i => M.spent a i t) e hm ((M.spentLaw a e t).1 0).continuous
    (M.spentLaw a e t).2.1 (fun i => M.spentMateOrthogonal a i e t t) b

end ForwardShapes

end QG.Scalar.Microscopic.PhysicalPolygonPackedMate
