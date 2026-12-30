import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! The physical Fock mate and scalar sign commute with the admitted
polygon-copy projectors and their original successors. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live Opening Table)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalAdmittedSymmetries

set_option autoImplicit false

open QG.Scalar.Binding
open PhysicalPolygonMate (reflect_rows density_reflect_ae factor_reflect_of_density profile_reflect)
open PhysicalPolygonRead (OrderedCoordinates jacobianWeight orderedWave ordered_sampling chart_pull_ae)
open private shellNeg_preserving reflect_involutive wave_mate_ordered from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate
open private occupied_mate from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
open private frequency_neg bandSum_neg from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

variable {c : Constants} {x : Realized c} {b : Radius} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape} {p : Packed s}
  {price : Body.Calibration b} {initial : ℕ} {energy τ C : ℝ}

private theorem bandLegs_neg {n : ℕ} (k : Shell n) (I : Set ℝ) :
    BodyPlacement.bandLegs c (-k) I = BodyPlacement.bandLegs c k I := by
  simp only [BodyPlacement.bandLegs, Pi.neg_apply, frequency_neg]

private theorem bandMomentum_neg {n : ℕ} (k : Shell n) (I : Set ℝ) :
    BodyPlacement.bandMomentum c (-k) I = -BodyPlacement.bandMomentum c k I := by
  simp only [BodyPlacement.bandMomentum, bandLegs_neg, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

private theorem momentum_neg {n : ℕ} (k : Shell n) :
    Body.momentum c (-k) = -Body.momentum c k := by
  simp only [Body.momentum, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

private theorem allowed_neg {n : ℕ} (k : Shell n) (σ : Spins n) :
    EmissionRest.Allowed c price s initial energy τ C (-k) σ ↔
      EmissionRest.Allowed c price s initial energy τ C k σ := by
  simp only [EmissionRest.Allowed, BodyPlacement.lowLegs, Body.energy, roundedSum, sumEnergy,
    EmissionRest.High, bandLegs_neg, bandSum_neg, bandMomentum_neg, Pi.neg_apply, frequency_neg,
    norm_neg]

private def mateResidual (F : Mat3 × Space3 → x.H.E) : Mat3 × Space3 → x.H.E :=
  fun q => mate x (F (q.1, -q.2))

private theorem residual_mate [SFinite μ] {F : Mat3 × Space3 → x.H.E}
    (hF : EmissionSpace.Residual x price s μ initial energy τ C F) :
    EmissionSpace.Residual x price s μ initial energy τ C (mateResidual F) := by
  have hneg : MeasurePreserving (fun q : Mat3 × Space3 => (q.1, -q.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure Space3))
  refine ⟨(RowMate.mateOp x.θ.boundary.symmetry).comp_memLp'
    (hF.1.comp_measurePreserving hneg), ?_⟩
  filter_upwards [hneg.quasiMeasurePreserving.ae hF.2] with q hq
  intro n
  filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry (F (q.1, -q.2)) n,
    (shellNeg_preserving n).quasiMeasurePreserving.ae (hq n)] with k hw hk σ hn
  have hk := hk σ (fun hz => hn (by simp only [mateResidual, mate, hw, QG.Boson.mateSector, hz, map_zero]))
  change ‖-q.2‖ ≤ _ ∧ ‖-q.2 + Body.momentum c (-k)‖ ≤ _ ∧
    EmissionRest.Allowed c price s initial energy τ C (-k) σ at hk
  simpa only [momentum_neg, ← neg_add, norm_neg, allowed_neg] using hk

private theorem signed_mate (M : Shapes A p) (d : Mesh s) (z : ScalarModel.BH.IdleLaw.Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (rev : Bool) (ζ : ℝ) (y : Shape41) :
    EmissionSpace.signed M d z e j (!rev) ζ (A.mirror y) =
      conj (EmissionSpace.signed M d z e j rev ζ y) := by
  cases rev <;> simp [EmissionSpace.signed, Chart.timeReverse, A.reflection y]

section Mate

variable {w : Field x} {f : Factors x} {J : ℝ} {bar : Barrier}
  {B : QG.Canonical.BH.System w f J bar} {P : Opening B s}

private theorem placed_mate
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    {M : Shapes P.polygonChart P.packed} {d : Mesh s} {z : ScalarModel.BH.IdleLaw.Slot}
    {e : PartnerFrame.Signs} {j : Fin P.packed.n} {rev : Bool}
    {F : Mat3 × Space3 → x.H.E} {v : x.H.E}
    (hv : EmissionSpace.Placed x P.polygonChart (EmissionSpace.signed M d z e j rev) F v) :
    EmissionSpace.Placed x P.polygonChart (EmissionSpace.signed M d z e j (!rev))
      (mateResidual F) (mate x v) := by
  let A := P.polygonChart
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  refine ⟨occupied_mate hv.1, ?_⟩
  intro odd
  have hWave := ae_all_iff.mpr (wave_mate_ordered hJ v odd)
  have hDen := (ae_restrict_iff' (A.measurableDomain odd)).mp (density_reflect_ae A odd (hJ odd))
  have hRows : ∀ᵐ a ∂rows P.frame.μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        A.factor c odd n (reflect A.mirror a) •
          orderedWave odd n (mate x v) (A.momenta (reflect A.mirror a)) (-k) σ τ =
        A.profile odd (reflect A.mirror a) τ •
          (EmissionSpace.signed M d z e j (!rev) (reflect A.mirror a).energy (reflect A.mirror a).shape *
            x.F.wave n (mateResidual F ((reflect A.mirror a).frame, (reflect A.mirror a).momentum)) (-k) σ) := by
    filter_upwards [hv.2 odd, hWave, hDen] with a hSource hWave hDen hd n
    have hRes := (shellNeg_preserving n).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F x.θ.boundary.symmetry (F (a.frame, a.momentum)) n)
    filter_upwards [hSource hd n, hWave n hd, hRes] with k hs hw hr σ τ
    have hres : x.F.wave n (mateResidual F ((reflect A.mirror a).frame, (reflect A.mirror a).momentum))
        (-k) σ = conj (x.F.wave n (F (a.frame, a.momentum)) k σ) := by
      simpa only [mateResidual, reflect, Row.frame, Row.momentum, neg_neg, QG.Boson.mateSector, mate]
        using congrFun hr σ
    rw [factor_reflect_of_density A hd (hDen hd), profile_reflect A hd, hw σ τ, hres]
    change _ = A.profile odd a τ •
      (EmissionSpace.signed M d z e j (!rev) a.energy (A.mirror a.shape) *
        conj (x.F.wave n (F (a.frame, a.momentum)) k σ))
    rw [signed_mate]
    simpa only [Complex.real_smul, map_mul, Complex.conj_ofReal, orderedWave] using congrArg conj (hs σ τ)
  have hRows := (ae_restrict_iff' (A.measurableDomain odd)).mpr hRows
  have hRows := (ae_restrict_iff' (A.measurableDomain odd)).mp
    ((reflect_rows A odd).quasiMeasurePreserving.ae hRows)
  filter_upwards [hRows] with a ha hd n
  have hk := (shellNeg_preserving n).quasiMeasurePreserving.ae (ha hd n)
  simpa only [reflect_involutive A a, neg_neg, orderedWave] using hk

end Mate

private theorem signed_odd {M : Shapes A p} {d : Mesh s} {z : ScalarModel.BH.IdleLaw.Slot}
    {e : PartnerFrame.Signs} {j : Fin p.n} {rev : Bool} {ζ : ℝ} {y : Shape41}
    (h : EmissionSpace.signed M d z e j rev ζ y ≠ 0) : A.oddShape y = e.2 := by
  have forward (y : Shape41) (hy : EmissionRadial.slotWave M d z e j ζ y ≠ 0) :
      A.oddShape y = e.2 := by
    cases z with
    | resident axis _ _ =>
      change (∑ i, ∑ l, waveGram (p.v i l) (p.key j) * p.pulse i ζ * M.live axis e i l y) ≠ 0 at hy
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact congrArg Prod.snd
        ((M.liveLaw axis e i l).2.2.2.1 y (subset_tsupport _ (right_ne_zero_of_mul hl))).2.1
    | departed axis date =>
      change _ * _ * M.spent axis e date y ≠ 0 at hy
      exact congrArg Prod.snd
        ((M.spentLaw axis e date).2.2.2 y (subset_tsupport _ (right_ne_zero_of_mul hy))).2.1
  cases rev
  · exact forward y h
  · rw [← A.reflectedOdd y]
    apply forward
    intro hz
    apply h
    simp [EmissionSpace.signed, Chart.timeReverse, hz]

private def carrierSign (odd : Bool) : ℂ := (-1 : ℂ) ^ scalarCount odd

private theorem weight_insert (odd : Bool) {n : ℕ} (σ : Spins n) (τ : Fin 16 → Axis × Axis) :
    RowSign.weight (insertSpins odd τ σ) = carrierSign odd * RowSign.weight σ := by
  change RowSign.weight (Fin.append (Fin.append (fun i : Fin 16 => Sum.inl (τ i))
    (fun _ : Fin (scalarCount odd) => sc)) σ) = _
  unfold RowSign.weight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.prod_univ_add]
  simp [carrierSign, sc]

private def signResidual (odd : Bool) (F : Mat3 × Space3 → x.H.E) : Mat3 × Space3 → x.H.E :=
  fun q => carrierSign odd • x.θ.boundary.symmetry.sign (F q)

private theorem wave_signResidual (odd : Bool) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (carrierSign odd • x.θ.boundary.symmetry.sign v) k σ =
        carrierSign odd * (RowSign.weight σ * x.F.wave n v k σ) := by
  filter_upwards [(sectors x).wave_smul n (carrierSign odd) (x.θ.boundary.symmetry.sign v),
    RowSign.wave_sign x.θ.boundary.symmetry n v] with k hsmul hs σ
  exact (congrFun hsmul σ).trans (congrArg (carrierSign odd * ·) (hs σ))

private theorem residual_sign (odd : Bool) {F : Mat3 × Space3 → x.H.E}
    (hF : EmissionSpace.Residual x price s μ initial energy τ C F) :
    EmissionSpace.Residual x price s μ initial energy τ C (signResidual odd F) := by
  refine ⟨(x.θ.boundary.symmetry.sign.toLinearIsometry.toContinuousLinearMap.comp_memLp' hF.1).const_smul
    (carrierSign odd), ?_⟩
  filter_upwards [hF.2] with q hq n
  filter_upwards [hq n, wave_signResidual odd (F q) n] with k hk hw σ hn
  apply hk σ
  intro hz
  apply hn
  simp only [signResidual, hw, hz, mul_zero]

private theorem placed_sign (chart : OrderedCoordinates (c := c) (x := x) A)
    {M : Shapes A p} {d : Mesh s} {z : ScalarModel.BH.IdleLaw.Slot} {e : PartnerFrame.Signs} {j : Fin p.n}
    {rev : Bool} {F : Mat3 × Space3 → x.H.E} {v : x.H.E}
    (hv : EmissionSpace.Placed x A (EmissionSpace.signed M d z e j rev) F v) :
    EmissionSpace.Placed x A (EmissionSpace.signed M d z e j rev)
      (signResidual e.2 F) (x.θ.boundary.symmetry.sign v) := by
  constructor
  · intro n
    filter_upwards [hv.1 n, RowSign.wave_sign x.θ.boundary.symmetry n v] with k hk hs σ hn
    apply hk σ
    intro hz
    exact hn (by rw [hs σ, hz, mul_zero])
  · intro odd
    have hs (n : ℕ) := Measure.ae_ae_of_ae_prod
      ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
        (RowSign.wave_sign x.θ.boundary.symmetry (16 + scalarCount odd + n) v))
    have hs := chart_pull_ae A (chart.jacobianMeasurable odd) (ae_all_iff.mpr hs)
    filter_upwards [hv.2 odd, hs] with a hsource hsign hd n
    filter_upwards [hsource hd n, hsign hd n, wave_signResidual e.2 (F (a.frame, a.momentum)) n]
      with k hs hw hr σ τ
    rw [hw (insertSpins odd τ σ), weight_insert]
    simp only [Complex.real_smul, signResidual, hr] at hs ⊢
    rw [mul_left_comm, hs]
    by_cases hf : EmissionSpace.signed M d z e j rev a.energy a.shape = 0
    · simp only [hf, zero_mul, mul_zero]
    · have he : odd = e.2 := ((A.regular odd a hd).2.2.2.1).symm.trans (signed_odd hf)
      rw [he]
      ring

section Admitted

open PhysicalAdmittedDepths (Apart Transport admittedLevels admitted_local level level_project level_range space)
open private dyadElementary dyad_span placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

variable {w : Field x} {f : Factors x} {J : ℝ} {bar : Barrier}
  {B : QG.Canonical.BH.System w f J bar} {T : Table B}
  {feed : ∀ q : Live B, Feed price (T.atKey q)} {IZ : Iso x.H x.H}
  (copies : ∀ q : Live B, EmissionSpace.Copies price (T.atKey q).initial
    (feed q).bodies.τ (feed q).bodies.C (T.atKey q).d (T.atKey q).polygonShapes IZ)
  (chart : ∀ q : Live B, OrderedCoordinates (c := c) (x := x) (T.atKey q).polygonChart)

include chart

private theorem on_space {σ : ℂ →+* ℂ} (L : x.H.E →SL[σ] x.H.E) (d j : ℕ)
    (hL : ∀ v ∈ dyadElementary copies d j,
      L v ∈ dyadElementary copies d j ∧ IZ (L v) = L (IZ v)) :
    ∀ v ∈ space copies d j, L v ∈ space copies d j ∧ IZ (L v) = L (IZ v) := by
  let K := space copies d j
  have hK : (K : Set x.H.E) = closure (Submodule.span ℂ (dyadElementary copies d j) : Set x.H.E) := by
    change closure (Submodule.span ℂ (PhysicalAdmittedDepths.generators copies d j) : Set x.H.E) = _
    rw [dyad_span copies chart]
  let S : Set x.H.E := {v | L v ∈ K ∧ IZ (L v) = L (IZ v)}
  have hclosed : IsClosed S := ((Submodule.isClosed_topologicalClosure _).preimage L.continuous).inter
    (isClosed_eq (IZ.continuous.comp L.continuous) (L.continuous.comp IZ.continuous))
  have hspan : (Submodule.span ℂ (dyadElementary copies d j) : Set x.H.E) ⊆ S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨hm, he⟩ := hL v hv
      refine ⟨?_, he⟩
      change L v ∈ (K : Set x.H.E)
      rw [hK]
      exact subset_closure (Submodule.subset_span hm)
    | zero => exact ⟨by rw [map_zero]; exact K.zero_mem, by simp⟩
    | add u v _ _ hu hv =>
      exact ⟨by simpa only [map_add] using K.add_mem hu.1 hv.1,
        by simp only [map_add, hu.2, hv.2]⟩
    | smul a u _ hu =>
      exact ⟨by simpa only [map_smulₛₗ] using K.smul_mem (σ a) hu.1,
        by rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, hu.2]⟩
  intro v hv
  change v ∈ (K : Set x.H.E) at hv
  rw [hK] at hv
  exact closure_minimal hspan hclosed hv

private theorem mate_on_elementary (d j : ℕ) {v : x.H.E}
    (hv : v ∈ dyadElementary copies d j) :
    mate x v ∈ dyadElementary copies d j ∧ IZ (mate x v) = mate x (IZ v) := by
  obtain ⟨q, hq, F, hF, z, i, rev, hv⟩ := hv
  let : IsProbabilityMeasure (T.atKey q).frame.μ := (T.atKey q).frame.uniform.1
  have hm := residual_mate hF
  have hp := placed_mate (chart q).jacobianMeasurable hv
  refine ⟨⟨q, hq, mateResidual F, hm, z, i, !rev, hp⟩, ?_⟩
  exact placed_unique (chart q) ((copies q).step _ hm d z i.1 i.2 (!rev) _ hp)
    (placed_mate (chart q).jacobianMeasurable ((copies q).step F hF d z i.1 i.2 rev v hv))

private theorem sign_on_elementary (d j : ℕ) {v : x.H.E}
    (hv : v ∈ dyadElementary copies d j) :
    x.θ.boundary.symmetry.sign v ∈ dyadElementary copies d j ∧
      IZ (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (IZ v) := by
  obtain ⟨q, hq, F, hF, z, i, rev, hv⟩ := hv
  have hm := residual_sign i.1.2 hF
  have hp := placed_sign (chart q) hv
  refine ⟨⟨q, hq, signResidual i.1.2 F, hm, z, i, rev, hp⟩, ?_⟩
  exact placed_unique (chart q) ((copies q).step _ hm d z i.1 i.2 rev _ hp)
    (placed_sign (chart q) ((copies q).step F hF d z i.1 i.2 rev v hv))

variable (apart : Apart copies) (transport : Transport copies)

/-- Physical antiunitary mate on every admitted projector and successor. -/
theorem mate_local : (admittedLevels copies apart transport).LocalIntertwining
    x.θ.boundary.symmetry.mate := by
  let L := RowMate.mateOp x.θ.boundary.symmetry
  have H (d j : ℕ) := on_space copies chart L d j (fun _ hv => mate_on_elementary copies chart d j hv)
  apply admitted_local copies apart transport _ ?_ (fun d j u hu => (H d j u hu).2)
  intro d j
  have hP := level_project copies d j
  apply RowMate.projection_commutes _ _ ⟨hP.2, hP.1⟩
  intro v hv
  change v ∈ (level copies d j).range at hv
  change L v ∈ (level copies d j).range
  rw [level_range] at hv ⊢
  exact (H d j v hv).1

/-- Physical scalar parity on every admitted projector and successor. -/
theorem sign_local : (admittedLevels copies apart transport).LocalIntertwining
    x.θ.boundary.symmetry.sign := by
  let L := unitaryOp x.θ.boundary.symmetry.sign
  have H (d j : ℕ) := on_space copies chart L d j (fun _ hv => sign_on_elementary copies chart d j hv)
  apply admitted_local copies apart transport _ ?_ (fun d j u hu => (H d j u hu).2)
  intro d j v
  let Q := level copies d j
  have hQ := level_project copies d j
  have h : Q * (L * Q) = L * Q := by
    ext u
    change Q (L (Q u)) = L (Q u)
    apply (PhysicalAdmittedDepths.level_fixed_iff copies d j _).mpr
    have hu : Q u ∈ Q.range := ⟨u, rfl⟩
    change Q u ∈ (level copies d j).range at hu
    rw [level_range] at hu
    exact (H d j (Q u) hu).1
  have hL : star L = L := (RowSign.sign_selfAdjoint x.θ.boundary.symmetry).star_eq
  have hQstar : star Q = Q := hQ.1.star_eq
  have h' : (Q * L) * Q = Q * L := by
    simpa only [star_mul, hQstar, hL] using congrArg star h
  exact congrArg (fun P : Op x.H => P v) (h'.symm.trans ((mul_assoc Q L Q).trans h))

end Admitted

end QG.Scalar.Microscopic.PhysicalAdmittedSymmetries
