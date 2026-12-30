import QG.Scalar.BlackHoles.Microscopic.Emission.InstalledOrbit
import QG.Scalar.BlackHoles.Evaporation.Observations.Charge
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceBeforeDetector
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRestore

/-! Retained-arm and charge comparisons on the canonical balance and its
original occupied orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalBalanceIdentification

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.BH (Occupation startTime)
open QG.Canonical.BH.IdleLaw
open QG.Canonical.BH.OldSource (ChannelIndex ReadPoint l2Error readMeasure retainedCharge)
open QG.ScalarModel.BH.IdleLaw (goodClock lateInput)
open QG.Scalar.Evaporation
open private beforeClip_borel beforeClip_bounds fock_orthogonal_of_disjoint
  from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceBeforeDetector
open private kept_atom from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAtomRead
open private squared_eLpNorm from QG.Scalar.BlackHoles.Evaporation.Clock.ClockRestore

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}

/-- The actual first component in ordinary coordinates, at the original cut. -/
def cosineColumn (D : Placement Y T) (u : x.H.E) (j : ℕ) : x.H.E :=
  f.occupied.symm (D.cosine j (D.Q j (lateInput f u)))

/-- The second component on the same cut and in the same ordinary field. -/
def sineColumn (D : Placement Y T) (u : x.H.E) (j : ℕ) : x.H.E :=
  D.second j (D.sine j (D.Q j (lateInput f u)))

/-- The full late projection of this input, in the original clock chart. -/
def lateProjection (D : Placement Y T) (u : x.H.E) : x.H.E :=
  f.occupied (D.oldImage.image (f.occupied.symm (lateInput f u)))

/-- The two actual component sums reconstruct the ordinary field up to the
norm of the single omitted clock projection. -/
theorem placed_sums_residual {u y z : x.H.E}
    (hCos : HasSum (cosineColumn D u) y) (hSin : HasSum (sineColumn D u) z) :
    ‖ordinary x u - (y + z)‖ = ‖lateInput f u - lateProjection D u‖ := by
  have hInstalled := installed_component_sum D (D.oldImage.original (lateInput f u))
  have he : y + z = x.J.symm (f.stopped (f.occupied.symm (lateProjection D u))) := by
    apply (hCos.add hSin).unique
    apply hInstalled.1.congr_fun
    intro j
    have hq : D.Q j (D.Q j (lateInput f u)) = D.Q j (lateInput f u) :=
      DFunLike.congr_fun (D.late j).2 (lateInput f u)
    simp only [cosineColumn, sineColumn, (D.angle j).1, (D.angle j).2,
      mul_apply_eq_comp, hq]
  rw [he, ← x.J.norm_map, map_sub]
  change ‖x.J (x.J.symm u) - x.J (x.J.symm (f.stopped (f.occupied.symm (lateProjection D u))))‖ = _
  rw [x.J.apply_symm_apply u]
  exact hInstalled.2

private theorem clipped_norm (S : Spectrum x.H) (hR : 0 ≤ R) (v : x.H.E) :
    ‖S.bounded (fun e => (QG.Canonical.BH.OldSource.clipped R e : ℂ)) v‖ ≤ R ^ 5 * ‖v‖ := by
  have hNorm := boundedNorm S (beforeClip_borel hR) (pow_nonneg hR 5) (fun e => by
    rw [Complex.norm_real, Real.norm_of_nonneg (beforeClip_bounds hR e).1]
    exact (beforeClip_bounds hR e).2)
  exact ((S.bounded (fun e => (QG.Canonical.BH.OldSource.clipped R e : ℂ))).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v))

/-- Once the physical before projection has an ordinary representative, the
same Hilbert error controls both clipped prices against the full cosine. -/
theorem beforeIdentification_of_projected_cosine (E : Balance N R) (hR : 0 ≤ R)
    {u y z : x.H.E} {κ δ : ℝ} (hCos : HasSum (cosineColumn D u) y)
    (hBefore : E.before (E.V (ordinary x u)) = E.V z)
    (hError : ‖z - y‖ ≤ κ) (hNorm : κ ≤ δ) (hCharge : (2 * R ^ 5) * κ ≤ δ) :
    beforeIdentification E u δ := by
  have hz : E.before (E.V z) = E.V z := by
    rw [← hBefore]
    exact DFunLike.congr_fun E.alternatives.1.2 _
  refine ⟨y, hCos, ?_, ?_⟩
  · rw [hBefore, ← map_sub, E.V.norm_map]
    exact hError.trans hNorm
  · obtain ⟨hHard, hOld⟩ := E.original z hz
    change retainedCharge E.V E.before E.hard _ (ordinary x u) y +
      retainedCharge E.V E.before E.old _ (ordinary x u) y ≤ δ
    unfold retainedCharge QG.Canonical.BH.OldSource.clipped
    rw [hBefore, hHard, hOld, ← map_sub E.V, ← map_sub E.V, E.V.norm_map, E.V.norm_map,
      ← map_sub, ← map_sub]
    have hh := (clipped_norm B.prices.hard hR (z-y)).trans
      (mul_le_mul_of_nonneg_left hError (pow_nonneg hR 5))
    have ho := (clipped_norm (B.prices.travelling R) hR (z-y)).trans
      (mul_le_mul_of_nonneg_left hError (pow_nonneg hR 5))
    exact (add_le_add hh ho).trans (by linarith [hCharge])

/-- A single budget contains the omitted clock norm, the first-arm loss at
the physical before detector and the leaked second arm at that detector. -/
def PlacedArmBounds (D : Placement Y T) (P : Op x.H) (u : x.H.E) (κ : ℝ) : Prop :=
  ∃ y z : x.H.E, HasSum (cosineColumn D u) y ∧ HasSum (sineColumn D u) z ∧
    ‖lateInput f u - lateProjection D u‖ + ‖P y - y‖ + ‖P z‖ ≤ κ

/-- The omitted clock norm and the two detector tails suffice for both the
retained norm and the two clipped reads. -/
theorem beforeIdentification_of_placed_arms (E : Balance N R) (P : Op x.H)
    (hBefore : ∀ v, E.before (E.V v) = E.V (P v)) (hR : 0 ≤ R)
    {u : x.H.E} {κ δ : ℝ} (h : PlacedArmBounds D P u κ)
    (hNorm : κ ≤ δ) (hCharge : (2 * R ^ 5) * κ ≤ δ) :
    beforeIdentification E u δ := by
  obtain ⟨y, z, hCos, hSin, hTail⟩ := h
  have hP : IsStarProjection E.before := ⟨E.alternatives.1.2, E.alternatives.1.1⟩
  have hContract (v : x.H.E) : ‖P v‖ ≤ ‖v‖ := by
    rw [← E.V.norm_map (P v), ← E.V.norm_map v, ← hBefore]
    exact (E.before.le_opNorm (E.V v)).trans
      ((mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg _)).trans_eq (one_mul _))
  have hSplit : P (ordinary x u) - y =
      (P (ordinary x u - (y + z)) + (P y - y)) + P z := by
    rw [map_sub, map_add]
    abel
  have hError : ‖P (ordinary x u) - y‖ ≤ κ := by
    rw [hSplit]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (hContract _) le_rfl) le_rfl).trans ?_
    rwa [placed_sums_residual hCos hSin]
  exact beforeIdentification_of_projected_cosine E hR hCos (hBefore _) hError hNorm hCharge

/-- A second arm entirely on good-clock Fock waves is killed by the projection onto the
pre-emission subspace, including sums with support in more than one number sector. -/
theorem detector_zero_of_goodClock (z : x.H.E)
    (hGood : ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n z k j ≠ 0 → goodClock c R k j) :
    balanceBeforeDetectorProjection x R z = 0 := by
  apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
  intro u hu
  have hOld := (balanceBeforeDetectorSpace_mem x R u).mp hu
  apply fock_orthogonal_of_disjoint
  intro n
  filter_upwards [hOld n, hGood n] with k hold hgood j
  by_cases hz : x.F.wave n z k j = 0
  · exact Or.inr hz
  · apply Or.inl
    by_contra hu0
    exact (hold j hu0).1 (hgood j hz)

/-- Exact detector support eliminates the two detector tails. The omitted
clock projection is then the sole error in the before comparison. -/
theorem placedArmBounds_of_detector_support {u y z : x.H.E} {κ : ℝ}
    (hCos : HasSum (cosineColumn D u) y) (hSin : HasSum (sineColumn D u) z)
    (hOld : ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n y k j ≠ 0 →
      ¬goodClock c R k j ∧ (n : ℝ) ≤ R ^ 5 ∧ Body.energy c k ≤ R ^ 5)
    (hGood : ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n z k j ≠ 0 → goodClock c R k j)
    (hOmit : ‖lateInput f u - lateProjection D u‖ ≤ κ) :
    PlacedArmBounds D (balanceBeforeDetectorProjection x R) u κ := by
  refine ⟨y, z, hCos, hSin, ?_⟩
  rw [(balanceBeforeDetectorProjection_fixed x R y).mpr hOld,
    detector_zero_of_goodClock z hGood]
  simpa using hOmit

/-- Specialization to the canonical balance assembled from the nonclock detector and the
literal admitted-slot reductions. -/
theorem physical_beforeIdentification
    (P : BalancePhysicalPrices (balanceBeforeDetector N R)) (hR : 0 ≤ R)
    (hSlots : ∀ s, BalanceSlotReductions N R s) {u : x.H.E} {κ δ : ℝ}
    (h : PlacedArmBounds D (balanceBeforeDetectorProjection x R) u κ)
    (hNorm : κ ≤ δ) (hCharge : (2 * R ^ 5) * κ ≤ δ) :
    beforeIdentification (balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots) u δ :=
  beforeIdentification_of_placed_arms _ _ (fun _ => rfl) hR h hNorm hCharge

/-- The unscaled true generator value is transported by the very same
wait as the incident column. Its three launch vectors are kept fixed. -/
def datedChargeImage (G : Fin 3 → x.H.E) (t : ℝ) (v : Letters.E) : x.H.E :=
  elapsed x t (∑ j, ⟪ket j, v⟫_ℂ • G j)

/-- The two retained-arm tests required in `idleAt` at every date from
activation through the observation endpoint, using three true launch graphs. -/
theorem actual_beforeIdentification (E : Balance N R) (P : Op x.H)
    (hBefore : ∀ v, E.before (E.V v) = E.V (P v)) (hR : 0 ≤ R)
    (A : Occupation B) (i : Bool) (hA : A.first ≤ R) (C : ℝ)
    (G : Fin 3 → x.H.E)
    (hG : ∀ j, Graph x.D.energy.operator ((A.cols i R hA).enter (ket j)) (G j))
    {κ δ : ℝ} (hNorm : κ ≤ δ) (hCharge : (2 * R ^ 5) * κ ≤ δ)
    (hArms : ∀ t ∈ Icc (startTime B R) (C * R ^ 3), ∀ v : Letters.E, ‖v‖ ≤ 1 →
      PlacedArmBounds D P (actualAt A i hA t v) κ ∧
      PlacedArmBounds D P ((c.mass)⁻¹ • datedChargeImage G t v) κ) :
    ∀ t ∈ Icc (startTime B R) (C * R ^ 3), ∀ v : Letters.E, ‖v‖ ≤ 1 →
      beforeIdentification E (actualAt A i hA t v) δ ∧
      ∃ y, Graph x.D.energy.operator (actualAt A i hA t v) y ∧
        beforeIdentification E ((c.mass)⁻¹ • y) δ := by
  intro t ht v hv
  obtain ⟨hu, hy⟩ := hArms t ht v hv
  exact ⟨beforeIdentification_of_placed_arms E P hBefore hR hu hNorm hCharge,
    datedChargeImage G t v, actualAt_graph_of_basis (A := A) (i := i) (h := hA) G hG t v,
    beforeIdentification_of_placed_arms E P hBefore hR hy hNorm hCharge⟩

section SlotRead

variable (P : BalancePhysicalPrices (balanceBeforeDetector N R)) (hR : 0 ≤ R)
  (hSlots : ∀ s, BalanceSlotReductions N R s)

/-- On an admitted atom, the original polygon view is the kept view in
each slot at its declared level. All other slot views vanish in L². -/
theorem admitted_atom_view (s : Live B) (m : ℕ) (hm : priceWindow R s (T.atKey s) m)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) :
    let E := balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots
    (N.image s).view z (E.atom s m (E.V v)) =
      if z.amount = m then (N.image s).view z (E.keep s v) else 0 := by
  change (N.image s).view z (balanceAtom N R s m v) =
    if z.amount = m then (N.image s).view z (balanceKeep N R s v) else 0
  have hAtom := kept_atom N R s m v
  have hKeep : balanceKeep N R s (balanceKeep N R s v) = balanceKeep N R s v :=
    DFunLike.congr_fun (balanceKeep_window N R s).1.2 v
  rw [← (hSlots s).isolates z _ hAtom, balanceAtom_part N R s m hm (hSlots s).keepPart z v]
  by_cases hz : z.amount = m
  · rw [ite_eq_left hz, ite_eq_left hz, (hSlots s).isolates z _ hKeep]
  · rw [ite_eq_right hz, ite_eq_right hz, map_zero]

private theorem unpack_eq_of_slot_view {s : Live B}
    {z : QG.ScalarModel.BH.IdleLaw.Slot} {u v : x.H.E}
    (h : (N.image s).view z u = (N.image s).view z v)
    (g : Mat3) (q : QG.Canonical.BH.OldSource.ChannelIndex (T.atKey s).partnerFrame.n)
    (X : Space3) (η : ℝ) : unpack N s z g q X η u = unpack N s z g q X η v := by
  have hRad (e : QG.Canonical.PartnerFrame.Signs) (k : Space3) :
      radialInverse N s z g e k η u = radialInverse N s z g e k η v := by
    unfold radialInverse
    rw [h]
  unfold unpack
  simp_rw [hRad]

/-- The frequency and position inverses use the same admitted atom on
its own level. The position inverse keeps the original shifted flight date. -/
theorem admitted_atom_slot_reads (s : Live B) (m : ℕ) (hm : priceWindow R s (T.atKey s) m)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (hz : z.amount = m) (v : x.H.E)
    (g : Mat3) (q : QG.Canonical.BH.OldSource.ChannelIndex (T.atKey s).partnerFrame.n)
    (X : Space3) (a : ℝ) :
    let E := balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots
    let w := E.atom s m (E.V v)
    unpack N s z g q X a w = unpack N s z g q X a (E.keep s v) ∧
    inPosition N s z g q X a w = inPosition N s z g q X a (E.keep s v) := by
  have hView := admitted_atom_view P hR hSlots s m hm z v
  dsimp only at hView ⊢
  rw [ite_eq_left hz] at hView
  refine ⟨unpack_eq_of_slot_view hView g q X a, ?_⟩
  unfold inPosition
  simp_rw [unpack_eq_of_slot_view hView g q X]

end SlotRead

private abbrev SlotCoordinates (n : ℕ) := Mat3 × ChannelIndex n × Space3 × ℝ

private def slotMeasure (μ : Measure Mat3) (n : ℕ) : Measure (SlotCoordinates n) :=
  μ.prod (Measure.count.prod (volume.prod volume))

/-- Integrate the squared error in each literal original slot over its
frame, signs, optional partner index, spatial and Fourier coordinates. -/
def measuredSlotError {H : Hilbert} (μ : Measure Mat3) (n : ℕ)
    (actual expected : ReadPoint n → H.E) : ℝ≥0∞ :=
  ∑' z : QG.ScalarModel.BH.IdleLaw.Slot, ∫⁻ q, ENNReal.ofReal (‖actual (z,q) - expected (z,q)‖ ^ 2)
    ∂(slotMeasure μ n)

theorem l2Error_sq_eq_measuredSlotError {H : Hilbert} (μ : Measure Mat3) [SFinite μ] (n : ℕ)
    {actual expected : ReadPoint n → H.E}
    (ha : MemLp actual 2 (readMeasure μ n)) (he : MemLp expected 2 (readMeasure μ n)) :
    l2Error (readMeasure μ n) actual expected ^ 2 = measuredSlotError μ n actual expected := by
  let : MeasurableSingletonClass QG.ScalarModel.BH.IdleLaw.Slot := ⟨fun _ => trivial⟩
  have hAE : AEStronglyMeasurable (actual - expected) (readMeasure μ n) :=
    ha.aestronglyMeasurable.sub he.aestronglyMeasurable
  unfold l2Error measuredSlotError
  rw [ite_eq_left ⟨he, ha⟩, squared_eLpNorm hAE]
  have hMeas : AEMeasurable (fun q : ReadPoint n => ENNReal.ofReal (‖actual q - expected q‖ ^ 2))
      (readMeasure μ n) := (hAE.norm.pow 2).aemeasurable.ennreal_ofReal
  change (∫⁻ q : ReadPoint n, ENNReal.ofReal (‖actual q - expected q‖ ^ 2)
      ∂(Measure.count.prod (slotMeasure μ n))) = _
  unfold slotMeasure
  rw [lintegral_prod _ hMeas, lintegral_count]

def atomFrequency (N : Link D L) (s : Live B) (m : ℕ) (a : x.H.E)
    (q : ReadPoint (T.atKey s).partnerFrame.n) : x.H.E :=
  if q.1.amount = m then unpack N s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 a else 0

def atomPosition (N : Link D L) (s : Live B) (m : ℕ) (a : x.H.E)
    (q : ReadPoint (T.atKey s).partnerFrame.n) : (T.atKey s).join.total.E :=
  if q.1.amount = m then inPosition N s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 a else 0

def atomFrequencyPrice (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) (a : x.H.E)
    (q : ReadPoint (T.atKey s).partnerFrame.n) : x.H.E :=
  QG.Canonical.BH.OldSource.clipped R q.2.2.2.2 • atomFrequency N s m a q

def atomWavePrice (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) (a : x.H.E)
    (q : ReadPoint (T.atKey s).partnerFrame.n) : x.H.E :=
  x.F.energy.bounded (fun e => ↑(QG.Canonical.BH.OldSource.clipped R (e/c.mass)))
    (atomFrequency N s m a q)

def atomGridPrice (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) (a : x.H.E)
    (q : ReadPoint (T.atKey s).partnerFrame.n) : (T.atKey s).join.total.E :=
  gridOperator (T := T) s R q.2.1 q.2.2.1.1 (atomPosition N s m a q)

/-- Domain certificates for the literal decoded atom targets. The position
and grid targets are used on nonempty levels. -/
def AtomTargetsL2 (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) (a : x.H.E) : Prop :=
  let μ := readMeasure (T.atKey s).frame.μ (T.atKey s).partnerFrame.n
  MemLp (atomFrequency N s m a) 2 μ ∧ MemLp (atomFrequencyPrice N R s m a) 2 μ ∧
    MemLp (atomWavePrice N R s m a) 2 μ ∧
    (m ≠ 0 → MemLp (atomPosition N s m a) 2 μ ∧ MemLp (atomGridPrice N R s m a) 2 μ)

/-- The five measured comparisons on the successful atom, with the
canonical empty-level rule and both shifted legs. -/
def measuredAtomError (E : Balance N R) {s : Live B} {m : ℕ}
    (I : AppliedInverse E s m) (v a : x.H.E) : ℝ≥0∞ :=
  let w := E.atom s m (E.V v)
  let P := T.atKey s
  measuredSlotError P.frame.μ P.partnerFrame.n (fun q => I.frequency.read w q) (atomFrequency N s m a) +
    measuredSlotError P.frame.μ P.partnerFrame.n (fun q => I.frequency.read (E.η w) q) (atomFrequencyPrice N R s m a) +
    measuredSlotError P.frame.μ P.partnerFrame.n (fun q => I.frequency.read (E.waves w) q) (atomWavePrice N R s m a) +
    if m = 0 then 0 else
      measuredSlotError P.frame.μ P.partnerFrame.n (fun q => I.position.read w q) (atomPosition N s m a) +
        measuredSlotError P.frame.μ P.partnerFrame.n (fun q => I.position.read (E.grid w) q) (atomGridPrice N R s m a)

section MeasuredRead

variable (P : BalancePhysicalPrices (balanceBeforeDetector N R)) (hR : 0 ≤ R)
  (hSlots : ∀ s, BalanceSlotReductions N R s)

/-- On each admitted atom of the assembly, the canonical error is exactly the sum of the
measured slot errors for the actual decoded atom. -/
theorem physical_atomError_eq_measured {s : Live B} {m : ℕ}
    (hm : priceWindow R s (T.atKey s) m)
    (I : AppliedInverse (balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots) s m)
    (v : x.H.E)
    (hL2 : AtomTargetsL2 N R s m (balanceAtom N R s m v)) :
    atomError _ I v = measuredAtomError _ I v (balanceAtom N R s m v) := by
  let E := balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots
  let a := balanceAtom N R s m v
  let n := (T.atKey s).partnerFrame.n
  let μ := (T.atKey s).frame.μ
  let := (T.atKey s).frame.uniform.1
  have hFreq (q : ReadPoint n) :
      (if q.1.amount = m then
        unpack N s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (E.keep s v) else 0) =
      atomFrequency N s m a q := by
    unfold atomFrequency
    split_ifs with hz
    · exact (admitted_atom_slot_reads P hR hSlots s m hm q.1 hz v q.2.1 q.2.2.1
        q.2.2.2.1 q.2.2.2.2).1.symm
    · rfl
  have hPos (q : ReadPoint n) :
      (if q.1.amount = m then
        inPosition N s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (E.keep s v) else 0) =
      atomPosition N s m a q := by
    unfold atomPosition
    split_ifs with hz
    · exact (admitted_atom_slot_reads P hR hSlots s m hm q.1 hz v q.2.1 q.2.2.1
        q.2.2.2.1 q.2.2.2.2).2.symm
    · rfl
  obtain ⟨hF, hη, hW, hP⟩ := hL2
  change atomError E I v = measuredAtomError E I v a
  unfold atomError
  dsimp only
  simp_rw [hFreq, hPos]
  let w := E.atom s m (E.V v)
  change l2Error (readMeasure μ n) (I.frequency.read w) (atomFrequency N s m a) ^ 2 +
    l2Error (readMeasure μ n) (I.frequency.read (E.η w)) (atomFrequencyPrice N R s m a) ^ 2 +
    l2Error (readMeasure μ n) (I.frequency.read (E.waves w)) (atomWavePrice N R s m a) ^ 2 +
    (if m = 0 then 0 else
      l2Error (readMeasure μ n) (I.position.read w) (atomPosition N s m a) ^ 2 +
      l2Error (readMeasure μ n) (I.position.read (E.grid w)) (atomGridPrice N R s m a) ^ 2) = _
  unfold measuredAtomError
  dsimp only
  rw [l2Error_sq_eq_measuredSlotError μ n (Lp.memLp _) hF,
    l2Error_sq_eq_measuredSlotError μ n (Lp.memLp _) hη,
    l2Error_sq_eq_measuredSlotError μ n (Lp.memLp _) hW]
  by_cases hz : m = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
  obtain ⟨hp, hg⟩ := hP hz
  rw [ite_eq_right hz, ite_eq_right hz, l2Error_sq_eq_measuredSlotError μ n (Lp.memLp _) hp,
    l2Error_sq_eq_measuredSlotError μ n (Lp.memLp _) hg]

/-- The joint slot budget runs over the literal admitted setting-level
pairs and the original measured coordinates on each slot. -/
def MeasuredChargeBudget (E : Balance N R) (I : ∀ s m, AppliedInverse E s m)
    (v : x.H.E) (δ : ℝ) : Prop :=
  (∀ s m, priceWindow R s (T.atKey s) m → AtomTargetsL2 N R s m (balanceAtom N R s m v)) ∧
    (∑' sm : Live B × ℕ, if priceWindow R sm.1 (T.atKey sm.1) sm.2 then
      measuredAtomError E (I sm.1 sm.2) v (balanceAtom N R sm.1 sm.2 v) else 0) ≤ ENNReal.ofReal (δ ^ 2)

/-- The charge identification is the summed measured budget on the
admitted atoms. Rejected atoms contribute zero. -/
theorem physical_chargeIdentification_of_measured
    (I : ∀ s m, AppliedInverse (balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots) s m)
    {v : x.H.E} {δ : ℝ}
    (h : MeasuredChargeBudget (balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots) I v δ) :
    chargeIdentification (balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots) I v δ := by
  obtain ⟨hL2, hBudget⟩ := h
  unfold chargeIdentification
  convert hBudget using 1
  apply tsum_congr
  intro sm
  by_cases hm : priceWindow R sm.1 (T.atKey sm.1) sm.2
  · simp only [ite_eq_left hm]
    exact physical_atomError_eq_measured P hR hSlots hm (I sm.1 sm.2) v (hL2 sm.1 sm.2 hm)
  · simp only [ite_eq_right hm]

/-- The four identification tests in `idleAt` on the original orbit and
its mass-scaled true charge image, for one balance and one applied inverse. -/
theorem physical_identifications_on_orbit (A : Occupation B) (i : Bool) (hA : A.first ≤ R) (C : ℝ)
    (G : Fin 3 → x.H.E)
    (hG : ∀ j, Graph x.D.energy.operator ((A.cols i R hA).enter (ket j)) (G j))
    {κ δ : ℝ} (hNorm : κ ≤ δ) (hCharge : (2 * R ^ 5) * κ ≤ δ)
    (hArms : ∀ t ∈ Icc (startTime B R) (C * R ^ 3), ∀ v : Letters.E, ‖v‖ ≤ 1 →
      PlacedArmBounds D (balanceBeforeDetectorProjection x R) (actualAt A i hA t v) κ ∧
      PlacedArmBounds D (balanceBeforeDetectorProjection x R) ((c.mass)⁻¹ • datedChargeImage G t v) κ) :
    let E := balancePhysicalAssembly (balanceBeforeDetector N R) P hR hSlots
    ∀ I : ∀ s m, AppliedInverse E s m,
      (∀ t ∈ Icc (startTime B R) (C * R ^ 3), ∀ v : Letters.E, ‖v‖ ≤ 1 →
        MeasuredChargeBudget E I (ordinary x (actualAt A i hA t v)) δ ∧
        MeasuredChargeBudget E I ((c.mass)⁻¹ • ordinary x (datedChargeImage G t v)) δ) →
      ∀ t ∈ Icc (startTime B R) (C * R ^ 3), ∀ v : Letters.E, ‖v‖ ≤ 1 →
        let u := actualAt A i hA t v
        beforeIdentification E u δ ∧ chargeIdentification E I (ordinary x u) δ ∧
        ∃ y, Graph x.D.energy.operator u y ∧
          beforeIdentification E ((c.mass)⁻¹ • y) δ ∧
          chargeIdentification E I ((c.mass)⁻¹ • ordinary x y) δ := by
  dsimp only
  intro I hMeasured t ht v hv
  obtain ⟨hu, hy⟩ := hArms t ht v hv
  obtain ⟨hU, hY⟩ := hMeasured t ht v hv
  exact ⟨physical_beforeIdentification P hR hSlots hu hNorm hCharge,
    physical_chargeIdentification_of_measured P hR hSlots I hU,
    datedChargeImage G t v, actualAt_graph_of_basis (A := A) (i := i) (h := hA) G hG t v,
    physical_beforeIdentification P hR hSlots hy hNorm hCharge,
    physical_chargeIdentification_of_measured P hR hSlots I hY⟩

end MeasuredRead

end QG.Scalar.Microscopic.PhysicalBalanceIdentification
