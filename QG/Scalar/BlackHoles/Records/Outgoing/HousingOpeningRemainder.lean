import QG.Scalar.BlackHoles.Records.Outgoing.HousingBeltTransfer
import QG.Scalar.BlackHoles.Records.Histories.ContactFlightBlocks
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowKernel

/-! The exact zero chart at either installed opening for the ordinary high housing factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Boson Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.CompactModes QG.Canonical.RelayBank
open private housingSectors housingFrequencyBand_measurable from
  QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private radialMemLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u v : t.Port} {q y δ : ℝ}

private theorem opening_basis_zero_of_high (A : Opening x H L v q y δ) (hR : 0 < R)
    (j : Fin A.n) {p : ℝ} (hp : 3 * bandwidth R < p) : A.basis j p = 0 := by
  obtain ⟨r, hr, he⟩ := A.eigen j
  have hW := openingWindow_positiveBand L hR y (radialMemLp (A.unit j j).1)
  have hB := ((A.unit j j).1.1 0).continuous
  have heq := Measure.eq_of_ae_eq he (hW.1 0).continuous (hB.const_smul r)
  have hη : L.slit.η p = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => hp.not_ge (L.slit.band.2.2.2 hx).2)
  have hwp := congrFun heq p
  change QG.Canonical.RelayBank.window L y (A.basis j) p = (r : ℂ) * A.basis j p at hwp
  have hzero : QG.Canonical.RelayBank.window L y (A.basis j) p = 0 := by
    simp [QG.Canonical.RelayBank.window, hη]
  rw [hzero] at hwp
  exact (mul_eq_zero.mp hwp.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1).ne')

/-- Each physical axis of the original opening is supported in the low
housing band. The span identity supplies the axis in the actual dilated
harmonic basis. -/
theorem opening_axis_housing_frequency (A : Opening x H L v q y δ) (hR : 0 < R)
    (i : ↥d.list × Fin A.n) :
    ∀ᵐ k : Space3 ∂volume, 3 * bandwidth R < frequency c k → A.axis i k = 0 := by
  let w := fun j : ↥d.list × Fin A.n =>
    dilate c.length (mode H j.1.val (A.basis j.2))
  obtain ⟨a, ha, he⟩ := (A.span (A.axis i)).mp
    ⟨A.axis i, Submodule.subset_span (mem_range_self i), EventuallyEq.rfl⟩
  filter_upwards [he] with k hk hfreq
  rw [hk]
  change a ∈ Submodule.span ℂ (range w) at ha
  have hs (j : ↥d.list × Fin A.n) : w j k = 0 := by
    have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
    have hnormeq : ‖c.length • k‖ = frequency c k := by
      rw [norm_smul, Real.norm_of_nonneg hl.le, frequency]
    have hz := opening_basis_zero_of_high A hR j.2 (hnormeq ▸ hfreq)
    funext σ
    simp only [w, dilate, mode, hz, zero_mul, zero_div, mul_zero, Pi.zero_apply]
  obtain ⟨coeff, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ha
  rw [← hc, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, hs j, smul_zero]

/-- Every ordinary vector of the high housing factor belongs to the
zero-occupation chart of the installed opening after its compact conjugation. -/
theorem housingHighFock_opening_vacuum (A : Opening x H L v q y δ) (hR : 0 < R)
    (v₀ : (housingHighFock x R).E) :
    (v₀ : x.H.E) ∈ A.control.put.symm '' range (A.frame.V 0) := by
  let I := (QG.Scalar.Fields.sharpOffBand (housingSectors x)
    (housingFrequencyBand (c := c) R)).subtypeL
  let Z := A.control.put.symm.toLinearIsometry.comp (A.frame.V 0)
  have hZ : IsClosed (range Z) := Z.isometry.isClosedEmbedding.isClosed_range
  let U := Z.toLinearMap.range
  have hcoh (f : ValidAmp) : I (housingHighCoherent x R f) ∈ U := by
    change (housingHighCoherent x R f : x.H.E) ∈ U
    rw [(housingFrequencySplit_coherent x R f f).1]
    let g := (housingFrequencyBand (c := c) R)ᶜ.indicator (f : Amp)
    have hg : Amplitude g := amplitude_offBand (housingFrequencyBand_measurable R) f.property
    have ha (i : ↥d.list × Fin A.n) : pairAmp (A.axis i) g = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [opening_axis_housing_frequency A hR i] with k hk
      by_cases h : k ∈ housingFrequencyBand (c := c) R
      · have hz : g k = 0 := indicator_of_notMem (notMem_compl_iff.mpr h) _
        simp [hz]
      · have hz := hk (lt_of_not_ge h)
        simp [hz]
    obtain ⟨w, ⟨u, rfl⟩, hw⟩ := ordinaryOccupation_vacuum_of_coherent A.installed hg ha
    exact ⟨u, hw⟩
  have hs : Submodule.span ℂ (range (housingHighCoherent x R)) ≤ U.comap I.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact hcoh f
  have hv : v₀ ∈ U.comap I.toLinearMap := by
    apply closure_minimal hs (hZ.preimage I.continuous)
    exact ((totalSpan _).mp (housingHighCoherent_total x R) v₀)
  obtain ⟨r, hr⟩ := hv
  exact ⟨A.frame.V 0 r, mem_range_self _, hr⟩

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ}

/-- Each row of the vacuum-soft housed block supplies an opening
remainder. In the original physical field coordinates its defect costs
only the number graph of that row. -/
theorem housingContact_opening_zero_remainder (A : Opening x H L v q y δ) (hR : 0 < R)
    (J : HousingTensor G) (u : t.Port) {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (N : ContactBlockIndex u a label → ℝ)
    (hN : ∀ k, let r := contactRowLevel u ha hl k
      numberGraph x (G.V r.1.val (ket r.2) x.o) (N k)) :
    ∃ rem : ContactBlockIndex u a label → A.frame.rem.E, ∀ k,
      let r := contactRowLevel u ha hl k
      A.frame.V 0 (rem k) = A.control.put (G.V r.1.val (ket r.2) x.o) ∧
      ‖contactBlockField J u ha hl J.softVacuum k - A.frame.V 0 (rem k)‖ ≤ δ * N k := by
  have hex (k : ContactBlockIndex u a label) :
      ∃ rem : A.frame.rem.E,
        let r := contactRowLevel u ha hl k
        A.frame.V 0 rem = A.control.put (G.V r.1.val (ket r.2) x.o) ∧
        ‖contactBlockField J u ha hl J.softVacuum k - A.frame.V 0 rem‖ ≤ δ * N k := by
    let r := contactRowLevel u ha hl k
    let w := G.V r.1.val (ket r.2) x.o
    let v₀ := housingBodyToHighFock x R J.bodyIso J.disjoint (J.level r.1 (ket r.2))
    have hw : w = (v₀ : x.H.E) := housingTensor_vacuum_field J r.1 (ket r.2)
    obtain ⟨z, ⟨rem, hr⟩, hz⟩ := housingHighFock_opening_vacuum A hR v₀
    have he : A.frame.V 0 rem = A.control.put w := by
      rw [hr, hw, ← hz, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨rem, he, ?_⟩
    have hfield : contactBlockField J u ha hl J.softVacuum k = x.J w := by
      unfold contactBlockField
      rw [J.vacuum]
    rw [hfield, he]
    change ‖x.J w - x.J (A.control.V w)‖ ≤ _
    rw [← map_sub, x.J.norm_map, norm_sub_rev]
    exact (A.control.close w (N k) (hN k)).1
  choose rem hrem using hex
  exact ⟨rem, hrem⟩

end QG.Scalar.Records
