import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledHousingContact
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

/-! Shared physical packet occupations on reached housing rows. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Boson Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.CompactModes QG.Canonical.RelayBank
open QG.Canonical.AppliedControls QG.Scalar.Microscopic QG.Scalar.Fields
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)

open private housingSectors housingSectors_expVec housingFrequencyBand_measurable from
  QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private openingOccupation_series from
  QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningOccupation
open private occupationProduct occupationCoefficient occupationProduct_eq_zero
  visitRemainder visitRemainderSubmodule remainderCoherent remainderCoherent_total
  modeInclusion modeInclusion_apply visitCoordinates_coherent occupationVector
  pairAmp_portSum_left orthogonal_closedSpan from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private occupationList from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
variable {R δ : ℝ}

private theorem canonical_zero_column {κ : Type} [DecidableEq κ]
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (r : visitRemainderSubmodule e (housingSectors x)) :
    (visitOccupationColumns (housingSectors x) e he ho).V 0 r = (r : x.H.E) := by
  let S := housingSectors x
  let V := visitOccupationColumns S e he ho
  apply DFunLike.congr_fun (onTotal (remainderCoherent_total e S)
    (T := (V.V 0).toContinuousLinearMap) (U := (visitRemainderSubmodule e S).subtypeL) ?_) r
  intro g
  have h := visitCoordinates_coherent e he ho S (0, g)
  have harg : physicalCoherent e S (0, g) = S.expVec g.val.val := by
    simp [physicalCoherent]
  rw [harg] at h
  have hh : occupationVector 0 (remainderCoherent e S g) =
      lp.single (E := fun _ : κ →₀ ℕ => (visitRemainder e S).E) 2 0 (remainderCoherent e S g) := by
    ext a
    by_cases ha : a = 0
    · subst a
      simp [occupationVector, occupationProduct]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
      have hz : occupationProduct (0 : κ → ℂ) a = 0 :=
        occupationProduct_eq_zero hi (by simp)
      simp [occupationVector, hz, ha]
  change modeInclusion e he ho S 0 (remainderCoherent e S g) = S.expVec g.val.val
  rw [modeInclusion_apply, ← hh, ← h, LinearIsometryEquiv.symm_apply_apply]

private theorem visit_single_coefficient {κ : Type} [DecidableEq κ] (z : κ → ℂ) (i : κ) (n : ℕ) :
    visitOccupationCoefficient z (Finsupp.single i n) = z i ^ n / (Real.sqrt n.factorial : ℂ) := by
  unfold visitOccupationCoefficient occupationProduct occupationCoefficient
  rw [Finsupp.prod_single_index (by simp)]

private theorem installed_axis_canonical {κ : Type} [Fintype κ]
    {C : Control x δ} {e : κ → Amp} {U : Algebra x.H} {chart : Columns x.H (κ → ℕ)}
    (I : Installed C e U chart)
    (r : visitRemainderSubmodule e (housingSectors x)) (i : κ) (n : ℕ) :
    C.put.symm (chart.V (axisOccupation i n) ((chart.V 0).toContinuousLinearMap.adjoint
      (C.put (r : x.H.E)))) =
    (visitOccupationColumns (housingSectors x) e (fun i => (I.orthogonal i i).1)
      (fun i j => (I.orthogonal i j).2)).V (Finsupp.single i n) r := by
  let S := housingSectors x
  let A := visitOccupationColumns S e (fun i => (I.orthogonal i i).1)
    (fun i j => (I.orthogonal i j).2)
  let T : A.rem.E →L[ℂ] x.H.E := C.put.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((chart.V (axisOccupation i n)).toContinuousLinearMap.comp
      ((chart.V 0).toContinuousLinearMap.adjoint.comp (C.put.toLinearIsometry.toContinuousLinearMap.comp
        (visitRemainderSubmodule e S).subtypeL)))
  change T r = (A.V (Finsupp.single i n)).toContinuousLinearMap r
  apply DFunLike.congr_fun (onTotal (remainderCoherent_total e S) ?_) r
  intro g
  let w := remainderCoherent e S g
  let rem := (chart.V 0).toContinuousLinearMap.adjoint (C.put (w : x.H.E))
  have hg : Amplitude g.val.val := g.val.property
  have hw : (w : x.H.E) = x.F.expVec g.val.val := housingSectors_expVec x hg
  obtain ⟨_, ⟨r₀, rfl⟩, hr⟩ := ordinaryOccupation_vacuum_of_coherent I hg g.property
  have hzero : C.put.symm (chart.V 0 rem) = x.F.expVec g.val.val := by
    have he := congrArg C.put hr
    rw [C.put.apply_symm_apply] at he
    have hrem : rem = r₀ := by
      change (chart.V 0).toContinuousLinearMap.adjoint (C.put (w : x.H.E)) = r₀
      rw [hw, ← he]
      exact DFunLike.congr_fun (chart.V 0).adjoint_comp_self r₀
    rw [hrem, hr]
  change C.put.symm (chart.V (axisOccupation i n) rem) = A.V (Finsupp.single i n) w
  apply eqByTotal S.total
  rintro ⟨f, hf⟩
  change ⟪S.expVec f, C.put.symm (chart.V (axisOccupation i n) rem)⟫_ℂ =
    ⟪S.expVec f, A.V (Finsupp.single i n) w⟫_ℂ
  let α := pairAmp f (e i)
  let β := pairAmp f g.val.val
  let a (m : ℕ) := (Real.sqrt m.factorial : ℂ)⁻¹ *
    ⟪S.expVec f, C.put.symm (chart.V (axisOccupation i m) rem)⟫_ℂ
  let b (m : ℕ) := α ^ m / (m.factorial : ℂ) * Complex.exp β
  have hA (z : ℂ) : HasSum (fun m => a m * z ^ m) (Complex.exp (z * α + β)) := by
    have hz := amplitude_smul z (I.orthogonal i i).1
    have hcross : pairAmp (z • e i) g.val.val = 0 := by
      rw [pair_smul_left, g.property i, mul_zero]
    have he : pairAmp (z • e i) (z • e i) = (‖z‖ ^ 2 : ℝ) := by
      rw [pair_smul_left, pair_smul_right, (I.orthogonal i i).2, ite_eq_left rfl, mul_one]
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' z
    have hcancel : ((‖z‖ ^ 2 / 2 : ℝ) : ℂ) + -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 = 0 := by
      push_cast
      ring
    have hs := openingOccupation_series I rem i z
    rw [hzero, x.F.ordinary _ _ hz hg, hcross, sub_zero, he, ← Complex.coe_smul,
      Complex.ofReal_exp, smul_smul, ← Complex.exp_add, hcancel, Complex.exp_zero, one_smul,
      ← housingSectors_expVec x (amplitude_add hz hg)] at hs
    have hpair := (innerSL ℂ (S.expVec f)).hasSum hs
    change HasSum _ ⟪S.expVec f, S.expVec (z • e i + g.val.val)⟫_ℂ at hpair
    rw [S.coherent_pair hf (amplitude_add hz hg), pair_add_right hz hg hf, pair_smul_right] at hpair
    refine hpair.congr_fun fun m => ?_
    simp only [innerSL_apply_apply, inner_smul_right, a, div_eq_mul_inv]
    ring
  have hB (z : ℂ) : HasSum (fun m => b m * z ^ m) (Complex.exp (z * α + β)) := by
    rw [Complex.exp_add, congrFun Complex.exp_eq_exp_ℂ (z * α)]
    refine ((NormedSpace.expSeries_div_hasSum_exp (z * α)).mul_right (Complex.exp β)).congr_fun fun m => ?_
    simp only [b, mul_pow, div_eq_mul_inv]
    ring
  have hD (z : ℂ) : HasSum (fun m => (a m - b m) * z ^ m) 0 := by
    simpa only [sub_self, sub_mul] using (hA z).sub (hB z)
  have hcoeff := sub_eq_zero.mp (power_coeff_zero hD n)
  have htest := visitOccupation_allocation S e (fun i => (I.orthogonal i i).1)
    (fun i j => (I.orthogonal i j).2) f hf (Finsupp.single i n) w
  change ⟪A.V (Finsupp.single i n) w, S.expVec f⟫_ℂ = _ at htest
  rw [visit_single_coefficient, canonical_zero_column] at htest
  have hwS : (w : x.H.E) = S.expVec g.val.val := rfl
  rw [hwS, S.coherent_pair hg hf] at htest
  have htarget : ⟪S.expVec f, A.V (Finsupp.single i n) w⟫_ℂ =
      α ^ n / (Real.sqrt n.factorial : ℂ) * Complex.exp β := by
    rw [← inner_conj_symm, htest, map_mul, map_div₀, map_pow, Complex.conj_ofReal, pair_conj,
      ← Complex.exp_conj, pair_conj]
  rw [htarget]
  have hs : (Real.sqrt n.factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt n.factorial : ℂ) ^ 2 = n.factorial := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    rfl
  apply mul_left_cancel₀ (inv_ne_zero hs)
  rw [show (Real.sqrt n.factorial : ℂ)⁻¹ * ⟪S.expVec f,
    C.put.symm (chart.V (axisOccupation i n) rem)⟫_ℂ = a n from rfl, hcoeff]
  dsimp only [b]
  rw [← hsq]
  field_simp

/-- The shared one-particle packet family with its actual low frequency cut. -/
structure HousingPacketFamily (c : Constants) (R : ℝ) (ι : Type) where
  axis : ι → Amp
  valid : ∀ j, Amplitude (axis j)
  orthogonal : ∀ j k, pairAmp (axis j) (axis k) = if j = k then 1 else 0
  band : ∀ j, ∀ᵐ p : Space3 ∂volume, 3 * bandwidth R < frequency c p → axis j p = 0

private def packetOccupation (P : HousingPacketFamily c R ι) (a : ι →₀ ℕ) : x.H.E :=
  visitOccupationVector (housingSectors x) P.axis P.valid P.orthogonal a

private theorem packetOccupation_support (P : HousingPacketFamily c R ι) (a : ι →₀ ℕ) (m : ℕ) :
    ∀ᵐ k : Shell m ∂volume, ∀ σ, x.F.wave m (packetOccupation (x := x) P a) k σ ≠ 0 →
      m = (occupationList a).length ∧ ∀ j, frequency c (k j) ≤ 3 * bandwidth R := by
  let Allowed (n : ℕ) (k : Shell n) (_ : Spins n) :=
    (∀ i j, 3 * bandwidth R < frequency c (k i) → P.axis j (k i) = 0) →
      n = (occupationList a).length ∧ ∀ i, frequency c (k i) ≤ 3 * bandwidth R
  have hs := visitOccupationVector_support (housingSectors x) P.axis P.valid P.orthogonal a
    Allowed (fun k σ π hslot hband => ⟨rfl, fun i => le_of_not_gt fun hi => by
      have hz := hband i ((occupationList a).get (π.symm i)) hi
      apply hslot (π.symm i)
      rw [Equiv.apply_symm_apply]
      exact congrFun hz _⟩) m
  have ha (i : Fin m) (j : ι) : ∀ᵐ k : Shell m ∂volume,
      3 * bandwidth R < frequency c (k i) → P.axis j (k i) = 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => (volume : Measure Space3)) i).ae (P.band j)
  filter_upwards [hs, ae_all_iff.mpr fun i => ae_all_iff.mpr (ha i)] with k hk hf σ h
  exact hk σ h hf

private def packetLow (P : HousingPacketFamily c R ι) (a : ι →₀ ℕ) : (housingLowFock x R).E :=
  ⟨packetOccupation P a, sharpOffBand_mem_of_wave (housingSectors x)
    (housingFrequencyBand_measurable R).compl
      (fun m => (packetOccupation_support (x := x) P a m).mono fun _ hk σ h j =>
        notMem_compl_iff.mpr ((hk σ h).2 j))⟩


/-- The degree of a shared packet occupation. -/
def packetOccupationCount (a : ι →₀ ℕ) : ℕ := a.sum (fun _ n => n)

omit [Fintype ι] in
private theorem packetOccupation_degree (a : ι →₀ ℕ) :
    (occupationList a).length = packetOccupationCount a := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- Update a single packet factor while retaining every other occupation. -/
def updatePacketOccupation (a : ι →₀ ℕ) (i : ι) (n : ℕ) : ι →₀ ℕ :=
  a.erase i + Finsupp.single i n

omit [Fintype ι] in
@[simp] theorem updatePacketOccupation_at (a : ι →₀ ℕ) (i : ι) (n : ℕ) :
    updatePacketOccupation a i n i = n := by
  simp [updatePacketOccupation]

omit [Fintype ι] in
@[simp] theorem updatePacketOccupation_off (a : ι →₀ ℕ) {i j : ι} (h : j ≠ i) (n : ℕ) :
    updatePacketOccupation a i n j = a j := by
  simp [updatePacketOccupation, h]

omit [Fintype ι] in
theorem updatePacketOccupation_self (a : ι →₀ ℕ) (i : ι) :
    updatePacketOccupation a i (a i) = a := by
  ext j
  by_cases hj : j = i <;> simp [hj]

omit [Fintype ι] in
private theorem updatePacketOccupation_coeff (z : ι → ℂ) (a : ι →₀ ℕ) (i : ι) (n : ℕ) :
    visitOccupationCoefficient z (updatePacketOccupation a i n) =
      visitOccupationCoefficient z (a.erase i) * (z i ^ n / (Real.sqrt n.factorial : ℂ)) := by
  unfold updatePacketOccupation visitOccupationCoefficient occupationProduct
  rw [Finsupp.prod_add_index_of_disjoint]
  · rw [Finsupp.prod_single_index (by simp [occupationCoefficient])]
    rfl
  · rw [Finset.disjoint_left]
    intro j hj hsingle
    have hne : j ≠ i := by rintro rfl; simp at hj
    simp [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hsingle

variable {d : Mesh} {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}
  {L : Route t} {H : Harmonics} {v : t.Port} {q y : ℝ}
  {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ}

private theorem packet_mem_soft (J : HousingTensor G) (P : HousingPacketFamily c R ι)
    (a : ι →₀ ℕ) (ha : packetOccupationCount a ≤ 2 * guard d R) :
    packetOccupation (x := x) P a ∈ range J.softIso := by
  rw [J.softSpace]
  intro m
  filter_upwards [packetOccupation_support (x := x) P a m] with k hk hbad
  funext σ
  by_contra hne
  obtain ⟨hm, hp⟩ := hk σ hne
  rcases hbad with hn | ⟨j, hj⟩
  · rw [hm, packetOccupation_degree] at hn
    exact hn.not_ge ha
  · exact hj.not_ge (hp j)

/-- The soft input in the literal housing obtained from the shared word.
This contains every occupied packet factor at once. -/
def housingPacketSoft (J : HousingTensor G) (P : HousingPacketFamily c R ι) (a : ι →₀ ℕ)
    (ha : packetOccupationCount a ≤ 2 * guard d R) : J.modes.E :=
  (packet_mem_soft J P a ha).choose

theorem housingPacketSoft_identified (J : HousingTensor G) (P : HousingPacketFamily c R ι)
    (a : ι →₀ ℕ) (ha : packetOccupationCount a ≤ 2 * guard d R) :
    J.softIso (housingPacketSoft J P a ha) = packetOccupation P a :=
  (packet_mem_soft J P a ha).choose_spec

theorem housingPacketSoft_zero (J : HousingTensor G) (P : HousingPacketFamily c R ι)
    (ha : packetOccupationCount (0 : ι →₀ ℕ) ≤ 2 * guard d R) :
    housingPacketSoft J P 0 ha = J.softVacuum := by
  apply J.softIso.injective
  rw [housingPacketSoft_identified, J.vacuum, packetOccupation, visitOccupationVector_zero,
    housingSectors_expVec x zero_amplitude]
  exact x.Q.vacuum.symm

private theorem packet_pair_coherent (P : HousingPacketFamily c R ι) (a : ι →₀ ℕ)
    (h : (housingHighFock x R).E) {g : Amp} (hg : Amplitude g) :
    ⟪(housingFrequencySplit x R).pair h (packetLow P a), x.F.expVec g⟫_ℂ =
      ⟪h, housingHighCoherent x R ⟨g, hg⟩⟫_ℂ *
        visitOccupationCoefficient (fun j => pairAmp (P.axis j) g) a := by
  let B := housingFrequencyBand (c := c) R
  let g₀ : ValidAmp := ⟨g, hg⟩
  have hsplit : (housingFrequencySplit x R).pair (housingHighCoherent x R g₀)
      (housingLowCoherent x R g₀) = x.F.expVec g := by
    rw [(housingFrequencySplit_coherent x R g₀ g₀).2.2]
    congr 1
    funext k
    by_cases hk : k ∈ B <;> simp [g₀, B, Set.indicator, hk]
  rw [← hsplit, (housingFrequencySplit x R).inner]
  change _ * ⟪packetOccupation P a, (housingLowCoherent x R g₀ : x.H.E)⟫_ℂ = _
  rw [(housingFrequencySplit_coherent x R g₀ g₀).2.1]
  have he : Amplitude (B.indicator g) := by
    simpa only [compl_compl] using amplitude_offBand (housingFrequencyBand_measurable (c := c) R).compl hg
  rw [← housingSectors_expVec x he, ← inner_conj_symm (packetOccupation P a),
    packetOccupation, visitOccupationVector_coherent _ P.axis P.valid P.orthogonal _ he, starRingEnd_self_apply]
  congr 2
  funext j
  apply integral_congr_ae
  filter_upwards [P.band j] with k hk
  by_cases hB : k ∈ B
  · rw [indicator_of_mem hB]
  · rw [indicator_of_notMem hB, hk (lt_of_not_ge hB)]
    simp

private theorem opening_highCoherent_add (A : Opening x H L v q y δ) (hR : 0 < R)
    (z : (↥d.list × Fin A.n) →₀ ℂ) {g : Amp} (hg : Amplitude g) :
    housingHighCoherent x R ⟨portSum A.axis z + g,
      amplitude_add (portSum_valid A.axis (fun i => (A.orthogonal i i).1) z) hg⟩ =
      housingHighCoherent x R ⟨g, hg⟩ := by
  let B := housingFrequencyBand (c := c) R
  let he := portSum_valid A.axis (fun i => (A.orthogonal i i).1) z
  let u : ValidAmp := ⟨portSum A.axis z + g, amplitude_add he hg⟩
  let w : ValidAmp := ⟨g, hg⟩
  apply Subtype.ext
  rw [(housingFrequencySplit_coherent x R u w).1, (housingFrequencySplit_coherent x R w w).1]
  have hae : Bᶜ.indicator (u : Amp) =ᵐ[volume] Bᶜ.indicator (w : Amp) := by
    filter_upwards [ae_all_iff.mpr (opening_axis_housing_frequency A hR)] with k hk
    by_cases hB : k ∈ B
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hB), indicator_of_notMem (notMem_compl_iff.mpr hB)]
    · rw [indicator_of_mem (mem_compl hB), indicator_of_mem (mem_compl hB)]
      change (portSum A.axis z) k + g k = g k
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      simp only [Pi.smul_apply, hk _ (lt_of_not_ge hB), smul_zero, Finset.sum_const_zero, zero_add]
  have hm := housingFrequencyBand_measurable (c := c) R
  rw [← housingSectors_expVec x (amplitude_offBand hm u.property),
    ← housingSectors_expVec x (amplitude_offBand hm w.property)]
  exact (housingSectors x).expVec_congr (amplitude_offBand hm u.property)
    (amplitude_offBand hm w.property) hae

private instance openingRemainder_hasProjection {κ : Type} (e : κ → Amp) :
    (visitRemainderSubmodule e (housingSectors x)).HasOrthogonalProjection := by
  let : CompleteSpace (visitRemainderSubmodule e (housingSectors x)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

private theorem opening_remainder_projection {κ : Type}
    (e : κ → Amp) (he : ∀ i, Amplitude (e i)) (z : κ →₀ ℂ) (g : RemainderAmplitude e) :
    (visitRemainderSubmodule e (housingSectors x)).starProjection
      (physicalCoherent e (housingSectors x) (z, g)) = (housingSectors x).expVec g.val.val := by
  let S := housingSectors x
  let Q := visitRemainderSubmodule e S
  apply Q.eq_starProjection_of_mem_orthogonal (remainderCoherent e S g).property
  apply orthogonal_closedSpan
  rintro _ ⟨h, rfl⟩
  rw [inner_sub_right]
  change ⟪S.expVec h.val.val, S.expVec (portSum e z + g.val.val)⟫_ℂ -
      ⟪S.expVec h.val.val, S.expVec g.val.val⟫_ℂ = 0
  have hz := portSum_valid e he z
  have hcross : pairAmp h.val.val (portSum e z) = 0 := by
    rw [← pair_conj, pairAmp_portSum_left e he z h.val.property]
    simp [h.property]
  rw [S.coherent_pair h.val.property (amplitude_add hz g.val.property),
    pair_add_right hz g.val.property h.val.property, hcross, zero_add,
    S.coherent_pair h.val.property g.val.property, sub_self]

/-- The same family factor is active at this opening, while all retained
packet factors are in the complement of the complete aperture list. -/
structure HousingPacketOpening (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) (i : ι) : Prop where
  active : P.axis i =ᵐ[volume] A.axis A.active
  outside : ∀ j, j ≠ i → ∀ l, pairAmp (P.axis j) (A.axis l) = 0

omit [Fintype ι] in
private theorem opening_packet_outside_pair (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) {i : ι} (h : HousingPacketOpening P A i)
    (z : (↥d.list × Fin A.n) →₀ ℂ) (g : RemainderAmplitude A.axis) {j : ι} (hj : j ≠ i) :
    pairAmp (P.axis j) (portSum A.axis z + g.val.val) = pairAmp (P.axis j) g.val.val := by
  rw [pair_add_right (portSum_valid A.axis (fun i => (A.orthogonal i i).1) z)
    g.val.property (P.valid j), ← pair_conj,
    pairAmp_portSum_left A.axis (fun i => (A.orthogonal i i).1) z (P.valid j)]
  rw [show (∑ l ∈ z.support, conj (z l) * pairAmp (A.axis l) (P.axis j)) = 0 by
    apply Finset.sum_eq_zero
    intro l _
    rw [← pair_conj, h.outside j hj l, map_zero, mul_zero], map_zero, zero_add]

omit [Fintype ι] in
private theorem opening_packet_active_pair (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) {i : ι} (h : HousingPacketOpening P A i)
    (z : (↥d.list × Fin A.n) →₀ ℂ) (g : RemainderAmplitude A.axis) :
    pairAmp (P.axis i) (portSum A.axis z + g.val.val) = z A.active := by
  rw [realFrame_pair_congr h.active EventuallyEq.rfl,
    pair_add_right (portSum_valid A.axis (fun i => (A.orthogonal i i).1) z)
      g.val.property (A.orthogonal A.active A.active).1,
    pairAmp_portSum_right A.axis (fun j => (A.orthogonal j j).1)
      (fun j k => (A.orthogonal j k).2), g.property, add_zero]

omit [Fintype ι] in
private theorem packetRemainder_coeff (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) {i : ι} (h : HousingPacketOpening P A i)
    (a : ι →₀ ℕ) (z : (↥d.list × Fin A.n) →₀ ℂ) (g : RemainderAmplitude A.axis) :
    visitOccupationCoefficient (fun j => pairAmp (P.axis j) (portSum A.axis z + g.val.val)) (a.erase i) =
      visitOccupationCoefficient (fun j => pairAmp (P.axis j) g.val.val) (a.erase i) := by
  unfold visitOccupationCoefficient occupationProduct occupationCoefficient
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j ≠ i := by
    rintro rfl
    simp at hj
  dsimp only
  rw [opening_packet_outside_pair P A h z g hne]

private theorem packet_chart_pair (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) (hR : 0 < R) {i : ι} (hi : HousingPacketOpening P A i)
    (a : ι →₀ ℕ) (h : (housingHighFock x R).E) (n : ℕ) :
    let base := (housingFrequencySplit x R).pair h (packetLow P (a.erase i))
    let rem := (A.frame.V 0).toContinuousLinearMap.adjoint (A.control.put base)
    A.control.put.symm (A.frame.V (axisOccupation A.active n) rem) =
      (housingFrequencySplit x R).pair h (packetLow P (updatePacketOccupation a i n)) := by
  classical
  let dec : DecidableEq (↥d.list × Fin A.n) := Classical.decEq _
  let S := housingSectors x
  let Q := visitRemainderSubmodule A.axis S
  let e := A.axis
  let he := fun j => (A.orthogonal j j).1
  have ho (j k : ↥d.list × Fin A.n) : pairAmp (e j) (e k) = @ite ℂ (j = k) (dec j k) 1 0 := by
    by_cases h : j = k
    · simpa only [ite_eq_left h] using (A.orthogonal j k).2
    · simpa only [ite_eq_right h] using (A.orthogonal j k).2
  let V := visitOccupationColumns S e he ho
  let base := (housingFrequencySplit x R).pair h (packetLow P (a.erase i))
  let r : Q := Q.orthogonalProjectionOnto base
  have hbase (z : (↥d.list × Fin A.n) →₀ ℂ) (g : RemainderAmplitude A.axis) :
      ⟪base, physicalCoherent A.axis S (z, g)⟫_ℂ = ⟪base, S.expVec g.val.val⟫_ℂ := by
    have hz := portSum_valid A.axis he z
    change ⟪base, S.expVec (portSum A.axis z + g.val.val)⟫_ℂ = _
    rw [housingSectors_expVec x (amplitude_add hz g.val.property),
      housingSectors_expVec x g.val.property, packet_pair_coherent P _ h (amplitude_add hz g.val.property),
      packet_pair_coherent P _ h g.val.property, opening_highCoherent_add A hR z g.val.property,
      packetRemainder_coeff P A hi a z g]
  have hr : (r : x.H.E) = base := by
    apply eqByTotal (physicalCoherent_total A.axis he S)
    rintro ⟨z, g⟩
    rw [← inner_conj_symm (physicalCoherent A.axis S (z, g)) (r : x.H.E),
      ← inner_conj_symm (physicalCoherent A.axis S (z, g)) base]
    congr 1
    change ⟪Q.starProjection base, _⟫_ℂ = _
    rw [Q.inner_starProjection_left_eq_right, opening_remainder_projection A.axis he, hbase]
  dsimp only
  change A.control.put.symm (A.frame.V (axisOccupation A.active n)
    ((A.frame.V 0).toContinuousLinearMap.adjoint (A.control.put base))) = _
  rw [← hr, installed_axis_canonical A.installed r A.active n]
  apply eqByTotal (physicalCoherent_total A.axis he S)
  rintro ⟨z, g⟩
  let w := (housingFrequencySplit x R).pair h (packetLow P (updatePacketOccupation a i n))
  change ⟪physicalCoherent A.axis S (z, g), V.V (Finsupp.single A.active n) r⟫_ℂ =
    ⟪physicalCoherent A.axis S (z, g), w⟫_ℂ
  rw [← inner_conj_symm (physicalCoherent A.axis S (z, g)) (V.V (Finsupp.single A.active n) r),
    ← inner_conj_symm (physicalCoherent A.axis S (z, g)) w]
  congr 1
  have hz := portSum_valid A.axis he z
  have hV := visitOccupation_allocation S A.axis he ho _ (amplitude_add hz g.val.property)
    (Finsupp.single A.active n) r
  change ⟪V.V (Finsupp.single A.active n) r, physicalCoherent A.axis S (z, g)⟫_ℂ = _ at hV
  have hbase' : ⟪base, S.expVec (portSum A.axis z + g.val.val)⟫_ℂ =
      ⟪base, S.expVec g.val.val⟫_ℂ := hbase z g
  rw [hV, visit_single_coefficient, canonical_zero_column, hr, hbase']
  have hactive : pairAmp (A.axis A.active) (portSum A.axis z + g.val.val) = z A.active := by
    rw [← realFrame_pair_congr hi.active EventuallyEq.rfl, opening_packet_active_pair P A hi]
  rw [hactive]
  change _ = ⟪w, S.expVec (portSum A.axis z + g.val.val)⟫_ℂ
  rw [housingSectors_expVec x (amplitude_add hz g.val.property), packet_pair_coherent P _ h
      (amplitude_add hz g.val.property), updatePacketOccupation_coeff, packetRemainder_coeff P A hi,
    opening_packet_active_pair P A hi, opening_highCoherent_add A hR z g.val.property,
    housingSectors_expVec x g.val.property, packet_pair_coherent P _ h g.val.property]
  ring


open private housingContactField_pair housingContactHigh_norm housingFrequencySplit_pure from
  QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningColumns
open private axisOccupation_at axisOccupation_change flightColumnError pulse_applied_norm_le from
  QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private contactLaunchTarget_axis contactReadTarget_axis from
  QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledHousingContact

/-- The original ordinary field of a contact row with the common packet word. -/
def housingPacketContactOrdinary (J₀ : HousingTensor G) (P : HousingPacketFamily c R ι)
    (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (word : ι →₀ ℕ) (k : ContactBlockIndex u a label) : x.H.E :=
  (housingFrequencySplit x R).pair (housingContactHigh J₀ u ha hl k) (packetLow P word)

/-- The common packet word adds its total degree to the installed high
row's number-graph weight. -/
theorem housingGridPacketContact_numberGraph
    {first : ℕ} {mass : LevelIndex d R s₀ → ℕ} {windows : LevelIndex d R s₀ → Set ℝ}
    (grid : HousingGridFamily x p first mass windows)
    (hgrid : ∀ (s : Fin (s₀ + 1)) u w, G.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w)
    (J₀ : HousingTensor G) (P : HousingPacketFamily c R ι) (u : t.Port)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (word : ι →₀ ℕ)
    (k : ContactBlockIndex u a label) :
    let r := contactRowLevel u ha hl k
    numberGraph x (housingPacketContactOrdinary J₀ P u ha hl word k)
      (Real.sqrt ((1 + ((seedSize (mass r) true + 3 + packetOccupationCount word : ℕ) : ℝ)) ^ 3)) := by
  dsimp only
  let r := contactRowLevel u ha hl k
  let h := housingContactHigh J₀ u ha hl k
  let l := packetLow (x := x) P word
  have he : (h : x.H.E) = (grid.column r : x.H.E) := by
    change J₀.bodyIso (J₀.level r.1 (ket r.2)) = _
    rw [← housingTensor_vacuum_field J₀, housingGrid_vacuum_field grid hgrid]
  have hhigh (m : ℕ) (hm : m ≠ seedSize (mass r) true + 3) :
      x.F.wave m (h : x.H.E) =ᵐ[volume] 0 := he ▸ grid.zero r m hm
  have hlow (m : ℕ) (hm : m ≠ packetOccupationCount word) :
      x.F.wave m (l : x.H.E) =ᵐ[volume] 0 := by
    filter_upwards [packetOccupation_support (x := x) P word m] with k hk
    funext σ
    by_contra hne
    exact hm ((hk σ hne).1.trans (packetOccupation_degree word))
  have hnorm : ‖l‖ = 1 := by
    have hv := congrArg Complex.re (visitOccupationVector_inner
      (housingSectors x) P.axis P.valid P.orthogonal word word)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, ite_eq_left rfl, Complex.one_re] at hv
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hv.trans (one_pow 2).symm)
  have hw : ‖(housingFrequencySplit x R).pair h l‖ = 1 := by
    rw [pairNorm, hnorm, mul_one, housingContactHigh_norm]
  simpa only [housingPacketContactOrdinary, hw, mul_one] using
    compactOccupation_numberGraph (housingFrequencySplit_pure h l hhigh hlow)

private theorem packetOpeningColumn_error (J₀ : HousingTensor G) (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) (hR : 0 < R) {i : ι} (hi : HousingPacketOpening P A i)
    (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (word : ι →₀ ℕ) (n : ℕ) (hn : packetOccupationCount (updatePacketOccupation word i n) ≤ 2 * guard d R)
    (k : ContactBlockIndex u a label) (K : ℝ)
    (hK : numberGraph x (housingPacketContactOrdinary J₀ P u ha hl (updatePacketOccupation word i n) k) K) :
    let base := housingPacketContactOrdinary J₀ P u ha hl (word.erase i) k
    let rem := (A.frame.V 0).toContinuousLinearMap.adjoint (A.control.put base)
    ‖A.frame.V (axisOccupation A.active n) rem -
      contactBlockField J₀ u ha hl (housingPacketSoft J₀ P (updatePacketOccupation word i n) hn) k‖ ≤ δ * K := by
  dsimp only
  let h := housingContactHigh J₀ u ha hl k
  let w := updatePacketOccupation word i n
  let phys := housingPacketContactOrdinary J₀ P u ha hl w k
  let chart := A.frame.V (axisOccupation A.active n)
    ((A.frame.V 0).toContinuousLinearMap.adjoint
      (A.control.put (housingPacketContactOrdinary J₀ P u ha hl (word.erase i) k)))
  have hc : chart = A.control.put phys := by
    have he := congrArg A.control.put (packet_chart_pair P A hR hi word h n)
    rw [A.control.put.apply_symm_apply] at he
    exact he
  have hfield := housingContactField_pair J₀ u ha hl k (housingPacketSoft J₀ P w hn) (packetLow P w)
    (housingPacketSoft_identified J₀ P w hn)
  change ‖chart - _‖ ≤ _
  rw [hc, hfield]
  change ‖x.J (A.control.V phys) - x.J phys‖ ≤ _
  rw [← x.J.map_sub, x.J.norm_map]
  exact (A.control.close phys K hK).1

variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀} {Y : Engine E}
  {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
  {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
  {J : Registers Z U counter digit}

private theorem packetContact_launch_action (A : Opening x H L v q 1 δ)
    (g : Pulse E.kit.H) (hg : sends A Z g)
    {u : t.Port} (hvu : v ≠ u) (number : PortOccupations t) (a : (↥d.list × Fin A.n) → ℕ)
    (r : LevelIndex d R s₀) (k : ℕ) (rem : A.frame.rem.E)
    (rest : Z.spectators.E) (rotor : E.frame.body.E) :
    let out := contactLaunchTarget A number a
    g.applied q (placed E (A.frame.V a rem)
      (Z.sector true (loanUp d R (some r)) (number.write u 0 k) rest) rotor) =
    placed E (A.frame.V out.1 rem)
      (Z.sector true (loanUp d R (some r)) (out.2.write u 0 k) rest) rotor := by
  let put := fun i n => placed E (A.frame.V i rem) (Z.sector true (loanUp d R (some r)) n rest) rotor
  have hact := hg true (loanUp d R (some r)) (number.write u 0 k) rest rotor a rem
  have h : g.applied q (put a (number.write u 0 k)) =
      put (contactLaunchTarget A (number.write u 0 k) a).1
        (contactLaunchTarget A (number.write u 0 k) a).2 := by
    dsimp only [contactLaunchTarget]
    exact hact.trans (by split_ifs <;> rfl)
  rwa [contactLaunchTarget_write A hvu] at h

/-- An earlier scheduled launch acts on its distinct matched factor of
the shared packet word. All other occupations and the high row are retained. -/
theorem scheduledLaunchPulse_packetHousing_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v))
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i : ι)
    (hi : HousingPacketOpening P (A.launch v q hq) i)
    (u : t.Port) (hvu : v ≠ u) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (rest : Z.spectators.E) (rotor : E.frame.body.E)
    (word : ι →₀ ℕ) (hn : packetOccupationCount word ≤ 2 * guard d R)
    (hactive : word i ≤ 2 * guard d R) (K K' : ContactBlockIndex u a label → ℝ) :
    let O := A.launch v q hq
    let out := contactLaunchTarget O number (axisOccupation O.active (word i))
    let word' := updatePacketOccupation word i (out.1 O.active)
    ∀ hn' : packetOccupationCount word' ≤ 2 * guard d R,
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word k) (K k)) →
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word' k) (K' k)) →
      ∀ k, ‖(scheduledLaunchPulse A pose hR v).applied q
          (contactBlockColumn u ha hl number (housingPacketSoft S P word hn) rest rotor k).vector -
        (contactBlockColumn u ha hl out.2 (housingPacketSoft S P word' hn') rest rotor k).vector‖ ≤
        (δ * K k + δ * K' k) * ‖rest‖ * ‖rotor‖ := by
  dsimp only
  intro hn' hK hK' k
  let O := A.launch v q hq
  let occ := axisOccupation O.active (word i)
  let out := contactLaunchTarget O number occ
  let m := out.1 O.active
  let word' := updatePacketOccupation word i m
  let base := housingPacketContactOrdinary S P u ha hl (word.erase i) k
  let rem := (O.frame.V 0).toContinuousLinearMap.adjoint (O.control.put base)
  let r := contactRowLevel u ha hl k
  have hm : out.1 = axisOccupation O.active m := (contactLaunchTarget_axis O number hactive).1
  have hact := packetContact_launch_action O (scheduledLaunchPulse A pose hR v)
    (scheduledLaunchPulse_action A pose hR v q hq) hvu number occ r k.val rem rest rotor
  dsimp only at hact
  change _ = placed E (O.frame.V out.1 rem)
    (Z.sector true (loanUp d R (some r)) (out.2.write u 0 k.val) rest) rotor at hact
  rw [hm] at hact
  have hsrc : packetOccupationCount (updatePacketOccupation word i (word i)) ≤ 2 * guard d R :=
    by simpa only [updatePacketOccupation_self] using hn
  have h1 : numberGraph x
      (housingPacketContactOrdinary S P u ha hl (updatePacketOccupation word i (word i)) k) (K k) :=
    by simpa only [updatePacketOccupation_self] using hK k
  have hi₁ := packetOpeningColumn_error S P O hR hi u ha hl word (word i) hsrc k (K k) h1
  have hi₂ := packetOpeningColumn_error S P O hR hi u ha hl word m hn' k (K' k) (hK' k)
  simp only [updatePacketOccupation_self] at hi₁
  have hstep := flightColumnError (scheduledLaunchPulse A pose hR v) q
    (contactBlockField S u ha hl (housingPacketSoft S P word hn) k) (O.frame.V occ rem)
    (O.frame.V (axisOccupation O.active m) rem)
    (contactBlockField S u ha hl (housingPacketSoft S P word' hn') k)
    (Z.sector true (loanUp d R (some r)) (number.write u 0 k.val) rest)
    (Z.sector true (loanUp d R (some r)) (out.2.write u 0 k.val) rest) rotor hact
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ← add_mul,
    norm_sub_rev (contactBlockField S u ha hl (housingPacketSoft S P word hn) k)] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hi₁ hi₂) (norm_nonneg rest)) (norm_nonneg rotor))

/-- The corresponding earlier scheduled read uses the literal resolved
guide remainder and the capped counter. Only the active packet factor changes. -/
theorem scheduledReadPulse_packetHousing_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hmean : ∀ q, 0 ≤ L.m q) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayReadFirst L v) (L.recv v))
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i : ι)
    (hi : HousingPacketOpening P (A.read v q hq) i)
    (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (guideCount : ℕ) (digitIn : Fin (s₀ + 1)) (tail : ℕ)
    (h : (A.activeGuide v q hq).rem.E) (hh : (A.activeGuide v q hq).remainder tail h = h)
    (z : J.rest.E) (rotor : E.frame.body.E)
    (word : ι →₀ ℕ) (hn : packetOccupationCount word ≤ 2 * guard d R)
    (hactive : word i ≤ 2 * guard d R) (K K' : ContactBlockIndex u a label → ℝ) :
    let O := A.read v q hq
    let B := A.activeGuide v q hq
    let out := contactReadTarget O (axisOccupation O.active (word i)) guideCount digitIn tail
    let word' := updatePacketOccupation word i (out.1 O.active)
    let rest := J.slots.V digitIn (J.split.pair (B.V guideCount h) z)
    let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
    ∀ hn' : packetOccupationCount word' ≤ 2 * guard d R,
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word k) (K k)) →
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word' k) (K' k)) →
      ∀ k, ‖(scheduledReadPulse A pose hR hmean v).applied q
          (contactBlockColumn u ha hl number (housingPacketSoft S P word hn) rest rotor k).vector -
        (contactBlockColumn u ha hl number (housingPacketSoft S P word' hn') rest' rotor k).vector‖ ≤
        (δ * K k + δ * K' k) * (‖h‖ * ‖z‖) * ‖rotor‖ := by
  dsimp only
  intro hn' hK hK' k
  let O := A.read v q hq
  let B := A.activeGuide v q hq
  let occ := axisOccupation O.active (word i)
  let out := contactReadTarget O occ guideCount digitIn tail
  let m := out.1 O.active
  let word' := updatePacketOccupation word i m
  let rest := J.slots.V digitIn (J.split.pair (B.V guideCount h) z)
  let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
  let r := contactRowLevel u ha hl k
  let base := housingPacketContactOrdinary S P u ha hl (word.erase i) k
  let rem := (O.frame.V 0).toContinuousLinearMap.adjoint (O.control.put base)
  let int := Z.sector true (loanUp d R (some r)) (number.write u 0 k.val)
  have hm : out.1 = axisOccupation O.active m := (contactReadTarget_axis O hactive guideCount digitIn tail).1
  obtain ⟨digitOut, hd, hact⟩ := scheduledReadPulse_action A pose hR hmean v q hq
    true (loanUp d R (some r)) (number.write u 0 k.val) z rotor occ rem guideCount digitIn h tail hh
  have he : digitOut = out.2.2 := Fin.ext hd
  subst digitOut
  change _ = placed E (O.frame.V out.1 rem) (int rest') rotor at hact
  rw [hm] at hact
  have hsrc : packetOccupationCount (updatePacketOccupation word i (word i)) ≤ 2 * guard d R :=
    by simpa only [updatePacketOccupation_self] using hn
  have h1 : numberGraph x
      (housingPacketContactOrdinary S P u ha hl (updatePacketOccupation word i (word i)) k) (K k) :=
    by simpa only [updatePacketOccupation_self] using hK k
  have hi₁ := packetOpeningColumn_error S P O hR hi u ha hl word (word i) hsrc k (K k) h1
  have hi₂ := packetOpeningColumn_error S P O hR hi u ha hl word m hn' k (K' k) (hK' k)
  simp only [updatePacketOccupation_self] at hi₁
  have hstep := flightColumnError (scheduledReadPulse A pose hR hmean v) q
    (contactBlockField S u ha hl (housingPacketSoft S P word hn) k) (O.frame.V occ rem)
    (O.frame.V (axisOccupation O.active m) rem)
    (contactBlockField S u ha hl (housingPacketSoft S P word' hn') k)
    (int rest) (int rest') rotor hact
  have hr : ‖int rest‖ = ‖h‖ * ‖z‖ := by simp only [int, rest, LinearIsometry.norm_map, pairNorm]
  have hr' : ‖int rest'‖ = ‖h‖ * ‖z‖ := by simp only [int, rest', LinearIsometry.norm_map, pairNorm]
  rw [hr, hr', ← add_mul, norm_sub_rev (contactBlockField S u ha hl (housingPacketSoft S P word hn) k)] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hi₁ hi₂) (mul_nonneg (norm_nonneg h) (norm_nonneg z)))
    (norm_nonneg rotor))

/-- An ordered scheduled launch and read on different packet factors.
The intermediate column has the same read guide register as the input.
The two compact comparison defects add in the placed Hilbert norm. -/
theorem scheduledLaunchThenReadPulse_packetHousing_error
    (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E) (hR : 0 < R)
    (hmean : ∀ q, 0 ≤ L.m q) (vₗ vᵣ : t.Port) (qₗ qᵣ : ℝ)
    (hₗ : qₗ ∈ Icc (relayLaunchFirst t vₗ) (portTime t vₗ))
    (hᵣ : qᵣ ∈ Icc (relayReadFirst L vᵣ) (L.recv vᵣ)) (_horder : qₗ ≤ qᵣ)
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i j : ι) (hji : j ≠ i)
    (hi : HousingPacketOpening P (A.launch vₗ qₗ hₗ) i)
    (hj : HousingPacketOpening P (A.read vᵣ qᵣ hᵣ) j)
    (u : t.Port) (hvu : vₗ ≠ u) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (guideCount : ℕ) (digitIn : Fin (s₀ + 1)) (tail : ℕ)
    (h : (A.activeGuide vᵣ qᵣ hᵣ).rem.E) (hh : (A.activeGuide vᵣ qᵣ hᵣ).remainder tail h = h)
    (z : J.rest.E) (rotor : E.frame.body.E) (word : ι →₀ ℕ)
    (hn : packetOccupationCount word ≤ 2 * guard d R)
    (hactₗ : word i ≤ 2 * guard d R) (hactᵣ : word j ≤ 2 * guard d R)
    (K₀ K₁ K₂ : ContactBlockIndex u a label → ℝ) :
    let Oₗ := A.launch vₗ qₗ hₗ
    let Oᵣ := A.read vᵣ qᵣ hᵣ
    let B := A.activeGuide vᵣ qᵣ hᵣ
    let outₗ := contactLaunchTarget Oₗ number (axisOccupation Oₗ.active (word i))
    let word₁ := updatePacketOccupation word i (outₗ.1 Oₗ.active)
    let outᵣ := contactReadTarget Oᵣ (axisOccupation Oᵣ.active (word₁ j)) guideCount digitIn tail
    let word₂ := updatePacketOccupation word₁ j (outᵣ.1 Oᵣ.active)
    let rest₀ := J.slots.V digitIn (J.split.pair (B.V guideCount h) z)
    let rest₂ := J.slots.V outᵣ.2.2 (J.split.pair (B.V outᵣ.2.1 h) z)
    ∀ (_hn₁ : packetOccupationCount word₁ ≤ 2 * guard d R)
      (hn₂ : packetOccupationCount word₂ ≤ 2 * guard d R),
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word k) (K₀ k)) →
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word₁ k) (K₁ k)) →
      (∀ k, numberGraph x (housingPacketContactOrdinary S P u ha hl word₂ k) (K₂ k)) →
      ∀ k, ‖(scheduledReadPulse A pose hR hmean vᵣ).applied qᵣ
          ((scheduledLaunchPulse A pose hR vₗ).applied qₗ
            (contactBlockColumn u ha hl number (housingPacketSoft S P word hn) rest₀ rotor k).vector) -
        (contactBlockColumn u ha hl outₗ.2 (housingPacketSoft S P word₂ hn₂) rest₂ rotor k).vector‖ ≤
        ((δ * K₀ k + δ * K₁ k) + (δ * K₁ k + δ * K₂ k)) * (‖h‖ * ‖z‖) * ‖rotor‖ := by
  dsimp only
  intro hn₁ hn₂ hK₀ hK₁ hK₂ k
  let Oₗ := A.launch vₗ qₗ hₗ
  let outₗ := contactLaunchTarget Oₗ number (axisOccupation Oₗ.active (word i))
  let word₁ := updatePacketOccupation word i (outₗ.1 Oₗ.active)
  let B := A.activeGuide vᵣ qᵣ hᵣ
  let rest₀ := J.slots.V digitIn (J.split.pair (B.V guideCount h) z)
  let mid := (contactBlockColumn u ha hl outₗ.2 (housingPacketSoft S P word₁ hn₁) rest₀ rotor k).vector
  let read := (scheduledReadPulse A pose hR hmean vᵣ).applied qᵣ
  have hr : ‖rest₀‖ = ‖h‖ * ‖z‖ := by
    simp only [rest₀, LinearIsometry.norm_map, pairNorm]
  have hact₁ : word₁ j ≤ 2 * guard d R :=
    (updatePacketOccupation_off word hji (outₗ.1 Oₗ.active)).symm ▸ hactᵣ
  have hlaunch := scheduledLaunchPulse_packetHousing_error A pose hR vₗ qₗ hₗ
    S P i hi u hvu ha hl number rest₀ rotor word hn hactₗ K₀ K₁ hn₁ hK₀ hK₁ k
  have hread := scheduledReadPulse_packetHousing_error A pose hR hmean vᵣ qᵣ hᵣ
    S P j hj u ha hl outₗ.2 guideCount digitIn tail h hh z rotor word₁ hn₁ hact₁ K₁ K₂ hn₂ hK₁ hK₂ k
  rw [hr] at hlaunch
  refine (norm_sub_le_norm_sub_add_norm_sub _ (read mid) _).trans ?_
  rw [← read.map_sub, add_mul, add_mul]
  exact add_le_add ((pulse_applied_norm_le (scheduledReadPulse A pose hR hmean vᵣ) qᵣ _).trans hlaunch) hread

end QG.Scalar.Records
