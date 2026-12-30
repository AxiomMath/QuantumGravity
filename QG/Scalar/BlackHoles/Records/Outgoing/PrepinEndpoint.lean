import QG.Scalar.BlackHoles.Records.Outgoing.PrepinEndpointRest
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulsePath
import QG.Scalar.BlackHoles.Records.Outgoing.InstalledRotorDomain

/-! The actual pre-pin endpoint, relative to the original receiver
comparison with its exact common loan phase and a chosen rotor center. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.BodyLaunch
open QG.Scalar.Binding.ReceiptPulsePath (wait_defect_le)

open private housingFreeGroup housingMassSpectrum_stone from QG.Scalar.BlackHoles.Records.Outgoing.MassNormalizedPin
open private housing_field_clock_scale from QG.Scalar.BlackHoles.Records.Outgoing.HousingContactBareGraph
open private placedSplit from QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem prepinForward_norm (s e : ℝ) : ‖forward 1 s e‖ = 1 := forwardNorm 1 s e

private theorem prepinForward_defect {K : Hilbert} (S : Spectrum K) {v v' : K.E}
    (hg : Graph S.operator v v') (s e : ℝ) :
    ‖S.bounded (forward 1 s) v - forward 1 s e • v‖ ≤ |s| * ‖v' - e • v‖ := by
  simpa only [forwardWave, div_one, abs_neg] using wait_defect_le S hg (-s) e

private theorem prepinHousingFree (s : ℝ) (v : x.H.E) :
    x.wait (c.length * s) v = (housingMassSpectrum x).bounded (forward 1 s) v := by
  have htime : -(c.mass⁻¹ * -s) * c.hbar = c.length * s := by
    have hmass := housing_field_clock_scale c
    have hh : c.length * c.mass = c.hbar := by
      rw [div_mul_eq_mul_div] at hmass
      simpa only [one_mul] using (div_eq_iff c.quantum.ne').mp hmass
    rw [← hh]
    have hm : c.mass ≠ 0 := by
      intro hs
      rw [hs, mul_zero] at hh
      exact c.quantum.ne' hh.symm
    field_simp [hm]
  have h := (housingMassSpectrum_stone x).1 (-s) v
  change x.wait (-(c.mass⁻¹ * -s) * c.hbar) v = _ at h
  rw [htime] at h
  rw [forwardWave, div_one]
  exact h

private theorem prepinForward_add {K : Hilbert} (S : Spectrum K) (a b : ℝ) (v : K.E) :
    S.bounded (forward 1 a) (S.bounded (forward 1 b) v) =
      S.bounded (forward 1 (a + b)) v := by
  rw [boundedMul _ (forwardBB _ _) (forwardBB _ _)]
  simp only [forwardWave, div_one, neg_add, waveAdd]

/-- The binding domain is supplied by the original outgoing binding chart
on the offset-adjusted input. Its centered norm is kept explicit. -/
theorem prepinBinding_domain (V : Run Q r) (ρ : ℝ) (v : (Dits Q.load.rem).E) :
    ∃ y, Graph V.commands.row.binding.operator
      (V.commands.row.body (Q.load.phaseAt ρ v)) y := by
  obtain ⟨y, _, _, hbody, _⟩ := V.commands.row.outgoingBinding 0 (Q.load.phaseAt ρ v)
  exact ⟨y, hbody⟩

/-- On the original comparison field the physical free wait differs from
the canonical receiver field by the binding drift, the grid matching
error, and the bare mass drift on the same receiver coefficients. -/
theorem prepinEndpoint_field (V : Run Q r) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-width R) (width R)) (v : (Dits Q.load.rem).E)
    {body' : Q.load.frame.Z.E}
    (hb : Graph V.commands.row.binding.operator
      (V.commands.row.body (Q.load.phaseAt ρ v)) body') :
    let a := V.commands.guides.last
    let q := loadTime R + 2
    let s := q - a
    let m := massLevel d R Q.start
    let field := x.J (Q.load.frame.divide.pair V.oldReceipt.empty
      (V.commands.row.bodyAt a ρ v))
    let grid := x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)
    ‖x.wait (c.length * s) field - grid‖ ≤
      |s| * ‖body' - m • V.commands.row.body (Q.load.phaseAt ρ v)‖ +
      δ * ‖v‖ + |s| * ((δ + ‖Q.level.correction‖) * ‖v‖) := by
  intro a q s m field grid
  let α := forward 1 s m
  let S := V.commands.row.binding
  let y := V.commands.row.body (Q.load.phaseAt ρ v)
  let L := x.J.toLinearIsometry.toContinuousLinearMap.comp
    (pairWith (swapLegs Q.load.frame.divide) V.oldReceipt.empty)
  let final := x.J (Q.load.frame.divide.pair V.oldReceipt.empty (V.commands.row.bodyAt q ρ v))
  have hL (z : Q.load.frame.Z.E) : ‖L z‖ = ‖z‖ := by
    change ‖x.J (Q.load.frame.divide.pair V.oldReceipt.empty z)‖ = ‖z‖
    rw [x.J.norm_map, pairNorm, V.oldReceipt.fieldVacuum.1, one_mul]
  have hb₁ : ‖α • field - final‖ ≤ |s| * ‖body' - m • y‖ := by
    have hqa : a - loadTime R + s = q - loadTime R := by dsimp only [s]; ring
    change ‖α • L (V.commands.row.bodyAt a ρ v) - L (V.commands.row.bodyAt q ρ v)‖ ≤ _
    rw [V.commands.row.phase, V.commands.row.phase, ← hqa, ← prepinForward_add,
      ← map_smul L, ← map_sub L, hL]
    change ‖α • QG.Oscillator.waitUnitary 1 S (a - loadTime R) y -
      QG.Oscillator.waitUnitary 1 S (a - loadTime R) (S.bounded (forward 1 s) y)‖ ≤ _
    rw [← map_smul, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact prepinForward_defect S hb s m
  have hb₂ : ‖final - grid‖ ≤ δ * ‖v‖ := by
    change ‖x.J (Q.load.frame.divide.pair V.oldReceipt.empty (V.commands.row.bodyAt q ρ v)) -
      x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)‖ ≤ _
    rw [← map_sub, x.J.norm_map]
    exact V.gridAction ρ hρ v
  obtain ⟨e, he, hg⟩ := prepinGridField_bareGraph Q (V.gridEntry q ρ v)
  have hm : Driven.raised d R Q.start = m := by
    change Driven.raised d R Q.start = massLevel d R Q.start
    rw [Driven.raised, boost, ite_eq_right (not_le.mpr Q.admissionLoan), add_zero]
  have hg' : Graph (housingMassSpectrum x).operator grid
      (m • grid + e - Q.level.correction grid) := by
    rw [hm] at hg
    exact hg
  have hgrid_norm : ‖grid‖ = ‖v‖ := by
    let k : Fin (Q.start + 1) := ⟨Q.start, Nat.lt_succ_self _⟩
    have hcol := Q.housing.identified k (V.gridEntry q ρ v) Q.housing.softVacuum
    rw [Q.housing.vacuum] at hcol
    have hvac : ‖Q.housing.softVacuum‖ = 1 := by
      rw [← Q.housing.softIso.norm_map, Q.housing.vacuum, show x.o = x.F.o from x.Q.vacuum]
      have hh := congrArg Complex.re (QG.Boson.vacuum_unit x.F)
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow 2).symm)
    change ‖x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)‖ = _
    rw [← hcol, x.J.norm_map, LinearIsometry.norm_map, pairNorm, LinearIsometry.norm_map,
      hvac, mul_one, LinearIsometry.norm_map]
  have hmass : ‖x.wait (c.length * s) grid - α • grid‖ ≤
      |s| * ((δ + ‖Q.level.correction‖) * ‖v‖) := by
    rw [prepinHousingFree]
    refine (prepinForward_defect _ hg' s m).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [show m • grid + e - Q.level.correction grid - m • grid = e - Q.level.correction grid by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, ← hgrid_norm]
    rw [LinearIsometry.norm_map] at he
    exact add_le_add (hgrid_norm ▸ he) (Q.level.correction.le_opNorm grid)
  have hα : ‖α‖ = 1 := prepinForward_norm _ _
  calc
    ‖x.wait (c.length * s) field - grid‖ =
      ‖x.wait (c.length * s) (α • field) - α • grid‖ := by
        rw [map_smul, ← smul_sub, norm_smul, hα, one_mul]
    _ ≤ ‖x.wait (c.length * s) (α • field) - x.wait (c.length * s) grid‖ +
        ‖x.wait (c.length * s) grid - α • grid‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ final _).trans (add_le_add hb₁ hb₂)) hmass

/-- The pin-entry comparison carries the exact loan phase. A chosen
center for the physical rotor price contributes its phase and only the
centered rotor graph defect times the original wait duration. -/
theorem prepinEndpoint_compare (V : Run Q r) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-width R) (width R))
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E)
    {body' : Q.load.frame.Z.E} (hb : Graph V.commands.row.binding.operator
      (V.commands.row.body (Q.load.phaseAt ρ v)) body')
    (center : ℝ) {rotor' : Q.base.kit.H.E}
    (hrotor : let q := loadTime R + 2
      let grid := x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)
      let ψ := placed Q.base grid (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u))
        Q.base.frame.initial
      Graph (placedRotorSpectrum Q.base).operator ψ rotor') :
    let a := V.commands.guides.last
    let q := loadTime R + 2
    let s := q - a
    let grid := x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)
    let ψ := placed Q.base grid (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u))
      Q.base.frame.initial
    let phase := forward 1 s (loan d.ζ R) * forward 1 s center
    let fieldCost := |s| * ‖body' - massLevel d R Q.start •
      V.commands.row.body (Q.load.phaseAt ρ v)‖ + δ * ‖v‖ +
      |s| * ((δ + ‖Q.level.correction‖) * ‖v‖)
    ‖Q.base.kit.free (c.length * s) (oldReceiptOrbit V ρ (Q.load.split.pair u v) a) -
      phase • ψ‖ ≤ fieldCost * ‖u‖ + |s| * ‖rotor' - center • ψ‖ := by
  intro a q s grid ψ phase fieldCost
  let field := x.J (Q.load.frame.divide.pair V.oldReceipt.empty (V.commands.row.bodyAt a ρ v))
  let stock := V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u)
  let L := pairWith (placedSplit Q.base) (Q.base.extras.pair stock Q.base.frame.initial)
  let U := placedRotorWait Q.base s
  let α := forward 1 s (loan d.ζ R)
  let β := forward 1 s center
  have hstock : ‖stock‖ = ‖u‖ := by
    dsimp only [stock]
    rw [V.oldStockAction, pairNorm, LinearIsometry.norm_map, V.inverse.oldInput.norm_map,
      oldReceiptVacuum_norm, mul_one]
  have hL (z : x.H.E) : ‖L z‖ = ‖z‖ * ‖u‖ := by
    change ‖Q.base.placed (Q.base.kit.split.pair z (Q.base.extras.pair stock Q.base.frame.initial))‖ = _
    rw [Q.base.placed.norm_map, pairNorm, pairNorm, hstock, Q.base.frame.prepared.1, mul_one]
  have hf : ‖x.wait (c.length * s) field - grid‖ ≤ fieldCost := prepinEndpoint_field V hρ v hb
  have hg : ‖U ψ - β • ψ‖ ≤ |s| * ‖rotor' - center • ψ‖ := by
    rw [← placedRotorSpectrum_forward]
    exact prepinForward_defect _ hrotor s center
  rw [prepinReceipt_free_stationaryRest]
  change ‖α • U (L (x.wait (c.length * s) field)) - (α * β) • ψ‖ ≤ _
  rw [← smul_smul, ← smul_sub, norm_smul, prepinForward_norm, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U ψ) _).trans (add_le_add ?_ hg)
  change ‖U (L (x.wait (c.length * s) field)) - U (L grid)‖ ≤ _
  rw [← map_sub, U.norm_map, ← map_sub, hL]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

/-- The ordinary reached column satisfies the same phase-compatible
receiver comparison after adding the actual loan error accumulated
during the wait. -/
theorem prepinEndpoint_ordinary (V : Run Q r) (hR : 1 ≤ R)
    {test ρ : ℝ} (chron : RelayBankChronology Q.route Q.bank test)
    (hρ : ρ ∈ Icc (-width R) (width R))
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E)
    {body' : Q.load.frame.Z.E} (hb : Graph V.commands.row.binding.operator
      (V.commands.row.body (Q.load.phaseAt ρ v)) body')
    (center : ℝ) {rotor' : Q.base.kit.H.E}
    (hrotor : let q := loadTime R + 2
      let grid := x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)
      let ψ := placed Q.base grid (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u))
        Q.base.frame.initial
      Graph (placedRotorSpectrum Q.base).operator ψ rotor') :
    let a := V.commands.guides.last
    let q := loadTime R + 2
    let s := q - a
    let grid := x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o)
    let initial := oldReceiptOrbit V ρ (Q.load.split.pair u v) a
    let ψ := placed Q.base grid (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u))
      Q.base.frame.initial
    let phase := forward 1 s (loan d.ζ R) * forward 1 s center
    let fieldCost := |s| * ‖body' - massLevel d R Q.start •
      V.commands.row.body (Q.load.phaseAt ρ v)‖ + δ * ‖v‖ +
      |s| * ((δ + ‖Q.level.correction‖) * ‖v‖)
    ‖prepinOrdinary V.engine a q initial - phase • ψ‖ ≤
      s * (C * (loan d.ζ R) ^ (-3 / 2 : ℝ)) * (‖u‖ * ‖v‖) +
      (fieldCost * ‖u‖ + |s| * ‖rotor' - center • ψ‖) := by
  intro a q s grid initial ψ phase fieldCost
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q.base.kit.free (c.length * s) initial) _).trans ?_
  exact add_le_add (prepinReceipt_ordinary_wait V hR chron V.commands.begin.2 le_rfl ρ u v)
    (prepinEndpoint_compare V hρ u v hb center hrotor)

/-- If the selected receipt reaches the pin date itself, the original
receiver estimate applies with no binding or placed-rotor graph premise. -/
theorem prepinEndpoint_ordinary_atReceiptEnd (V : Run Q r)
    (hdate : V.commands.guides.last = loadTime R + 2)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-width R) (width R))
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let q := loadTime R + 2
    let ψ := placed Q.base (x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o))
      (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u)) Q.base.frame.initial
    ‖prepinOrdinary V.engine V.commands.guides.last q
        (oldReceiptOrbit V ρ (Q.load.split.pair u v) V.commands.guides.last) - ψ‖ ≤
      δ * ‖v‖ * ‖u‖ := by
  intro q ψ
  rw [hdate]
  have hinit (z : Q.base.kit.H.E) : prepinOrdinary V.engine q q z = z := by
    exact QG.Scalar.Binding.ReceiptEvolutionGraph.evolution_initial _ _ _ _ _ q z
  rw [hinit]
  exact oldReceiptOrbit_gridEntry_error V hρ u v

end QG.Scalar.Records
