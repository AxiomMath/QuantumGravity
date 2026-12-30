import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
import QG.Scalar.Integration.Emission.RegisteredStationaryCoefficients
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum

/-! The low and empty residual multiplier on the original stationary synthesis. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw
  (Opening Feed Live RecoilSpace RecoilTransform fieldContinued travelling polygonMeasure)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOrderedLowResidual

open PhysicalPackedCoefficientSynthesis
  (JointContinuation jointContinuation keyIntegral recoilKey synthesis coefficient
    coefficient_identity synthesis_memLp recoilKey_memLp)
open PhysicalPolygonResidualSupport (recoil_commute_compLp)
open PhysicalStationaryOpening (Family)
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity
  registeredStationaryPolygon_key_memLp)
open QG.Scalar.Records.RotorFubini (ae_memLp_fibreSection)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private positiveMeasure frameMomentum guarded guarded_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private ae_guardReorder keyIntegrable regroup_preserving
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

set_option autoImplicit false
set_option maxHeartbeats 1100000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}

private theorem zero_mass_le (s : QG.ScalarModel.BH.IdleLaw.Setting) :
    mass s 0 ≤ threshold s := by
  simp only [QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, threshold]
  exact Real.rpow_nonneg (by unfold r; positivity) _

/-- The existing post-pack cut at the empty label reads precisely the
unchanged low residual multiplier of every small or empty slot. -/
theorem lowRest_iff_afterCut (u : x.H.E) :
    BodyPlacement.LowRest x s u ↔ PhysicalPostCut.afterCut x s 0 u = u := by
  have hw := PhysicalPostCut.afterCut_spec x s 0 u
  rw [PostCut.After, ite_eq_right (not_lt_of_ge (zero_mass_le s))] at hw
  constructor
  · intro h
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro n
    filter_upwards [hw n, h n] with k hk hs
    rw [hk]
    by_cases hLow : EmissionRest.Low c s k
    · rw [ite_eq_left hLow]
    · rw [ite_eq_right hLow]
      exact (funext fun σ => not_ne_iff.mp (fun hne => hLow (hs σ hne))).symm
  · intro h
    rw [← h]
    exact PhysicalPostCut.afterCut_lowRest x s (not_lt_of_ge (zero_mass_le s)) u

variable (G : Feed p P)

/-- Below the threshold the legal partner label is exactly `none`.
The original pack keeps all four low cuts, and the restoration phase
preserves the residual momentum and spin support. -/
theorem fieldContinued_lowRest (z : Slot) (hLow : mass s z.amount ≤ threshold s)
    (v : x.H.E) (g : Mat3) (a : PartnerFrame.Signs) (q : Four) :
    BodyPlacement.LowRest x s (fieldContinued G v g a z q) := by
  let trav := travelling G v g a z
  have hField : fieldContinued G v g a z q = restore x 0 q.2 (G.pack z (trav none q)) := by
    unfold QG.Canonical.BH.IdleLaw.fieldContinued
    congr 1
    rw [Fintype.sum_option]
    simp [Feed.place, PartnerWalk.legal, hLow, not_lt_of_ge hLow, trav]
  rw [hField]
  apply PhysicalOrderedSameArmGram.restore_supported
  change BodyPlacement.LowRest x s (G.pack z (trav none q))
  simpa only [ite_eq_right (not_lt_of_ge hLow)] using G.cuts z (trav none q)

/-- Dated and undated departures both use the same empty-body multiplier. -/
theorem departed_fieldContinued_lowRest (i : Fin 3) (d : Option ℕ)
    (v : x.H.E) (g : Mat3) (a : PartnerFrame.Signs) (q : Four) :
    BodyPlacement.LowRest x s (fieldContinued G v g a (.departed i d) q) :=
  fieldContinued_lowRest G (.departed i d) (zero_mass_le s) v g a q

/-- The exact low residual mask on the physical Hilbert fibre commutes
with the recoil Fourier transform on the Fourier `L²` class. -/
theorem recoil_lowRest (T : RecoilTransform x.H) (u : RecoilSpace x.H)
    (h : ∀ᵐ q ∂volume, BodyPlacement.LowRest x s (u q)) :
    ∀ᵐ q ∂volume, BodyPlacement.LowRest x s (T.fourier u q) := by
  let cut := PhysicalPostCut.afterCut x s 0
  have hFix : cut.compLp u = u := Lp.ext (by
    filter_upwards [cut.coeFn_compLp u, h] with q hq hLow
    rw [hq, (lowRest_iff_afterCut _).mp hLow])
  have hFourier := recoil_commute_compLp T cut u
  rw [hFix] at hFourier
  filter_upwards [cut.coeFn_compLp (T.fourier u)] with q hq
  apply (lowRest_iff_afterCut _).mpr
  exact hq.symm.trans (congrArg (fun U : RecoilSpace x.H => U q) hFourier.symm)

/-- The joint stationary continuation retains the low support under the
original Haar and recoil product measure. -/
theorem transform_lowRest {z : Slot} {v : x.H.E}
    (hLow : mass s z.amount ≤ threshold s) (U : JointContinuation G v z)
    (a : PartnerFrame.Signs) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      BodyPlacement.LowRest x s (U.transform a q) := by
  borelize x.H.E
  let cut := PhysicalPostCut.afterCut x s 0
  let hM := (U.square a).aestronglyMeasurable
  let W := hM.mk (U.transform a)
  have hae : U.transform a =ᵐ[P.frame.μ.prod (volume : Measure Four)] W := hM.ae_eq_mk
  have hMeas : MeasurableSet {q | cut (W q) = W q} :=
    measurableSet_eq_fun (cut.continuous.measurable.comp hM.stronglyMeasurable_mk.measurable)
      hM.stronglyMeasurable_mk.measurable
  have hFixed : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), cut (W q) = W q := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
    filter_upwards [U.section_ae, U.transform_ae, Measure.ae_ae_of_ae_prod hae] with g hin hT hW
    have hInput : ∀ᵐ q : Four ∂volume, BodyPlacement.LowRest x s (U.input g a q) :=
      (hin a).mono fun q hq => hq ▸ fieldContinued_lowRest G z hLow v g a q
    filter_upwards [recoil_lowRest G.recoil (U.input g a) hInput, hT a, hW] with q hR hTq hWq
    rw [← hWq, hTq]
    exact (lowRest_iff_afterCut _).mp hR
  filter_upwards [hae, hFixed] with q hq hLow
  exact (lowRest_iff_afterCut _).mpr (hq ▸ hLow)

/-- An operator on the residual Hilbert space may depend on frame and
carrier momentum. If it fixes the input at almost every radial energy,
it fixes the exact guarded integral against a packed key. -/
theorem recoilKey_fixed (T : Mat3 × Space3 → Op x.H)
    {R : Mat3 × Four → x.H.E} (hR : MemLp R 2 (P.frame.μ.prod volume))
    (hFixed : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), T (q.1,q.2.2) (R q) = R q)
    (j : Fin P.packed.n) (hk : MemLp (P.packed.key j) 2 positiveMeasure) :
    ∀ᵐ q ∂frameMomentum P.frame.μ, T q (recoilKey P R j q) = recoilKey P R j q := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hF := Measure.ae_ae_of_ae_prod (ae_guardReorder P hFixed)
  filter_upwards [hF, ae_memLp_fibreSection (guarded_memLp (s := s) hR)] with q hq hMem
  have hInt := keyIntegrable hk hMem
  unfold recoilKey keyIntegral
  rw [← (T q).integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [hq] with η hη
  rw [map_smul]
  have hGuard : T q (guarded s R (q,η)) = guarded s R (q,η) := by
    by_cases h : ‖q.2‖ ≤ r s.1 ^ (3 / 4 : ℝ)
    · simpa only [guarded, h, ite_true] using hη
    · simp only [guarded, h, ite_false, map_zero]
  rw [hGuard]

/-- The packed radial synthesis preserves this frame and momentum
dependent cut on the unchanged signed, energy and shape coordinates. -/
theorem synthesis_fixed (T : Mat3 × Space3 → Op x.H)
    (z : Slot) {R : PartnerFrame.Signs → Mat3 × Four → x.H.E}
    (hR : ∀ a, MemLp (R a) 2 (P.frame.μ.prod volume))
    (hFixed : ∀ a, ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      T (q.1,q.2.2) (R a q) = R a q)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q : PhysicalPolygonRead.Base ∂polygonMeasure P.frame.μ,
      T (q.1,q.2.1) (synthesis P z R q) = synthesis P z R q := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hF : ∀ᵐ q ∂frameMomentum P.frame.μ, ∀ a j,
      T q (recoilKey P (R a) j q) = recoilKey P (R a) j q := by
    exact ae_all_iff.mpr fun a => ae_all_iff.mpr fun j =>
      recoilKey_fixed T (hR a) (hFixed a) j ((hk j).restrict _)
  have hLift := (regroup_preserving P).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae hF)
  filter_upwards [hLift] with q hq
  change ∀ a j, T (q.1,q.2.1) (recoilKey P (R a) j (q.1,q.2.1)) =
    recoilKey P (R a) j (q.1,q.2.1) at hq
  simp only [synthesis, map_sum, map_smul, hq]

/-- All four low and empty cuts survive the actual finite signed
synthesis and the passage to the coefficient `L²` class. -/
theorem coefficient_lowRest {z : Slot} {v : x.H.E}
    (hLow : mass s z.amount ≤ threshold s) (U : JointContinuation G v z)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, BodyPlacement.LowRest x s (coefficient G U hk q) := by
  have h := synthesis_fixed (fun _ => PhysicalPostCut.afterCut x s 0) z U.square
    (fun a => (transform_lowRest G hLow U a).mono fun _ hq => (lowRest_iff_afterCut _).mp hq) hk
  filter_upwards [h, (synthesis_memLp P z U.square hk).coeFn_toLp] with q hq hRead
  change coefficient G U hk q = synthesis P z U.transform q at hRead
  exact hRead ▸ (lowRest_iff_afterCut _).mpr hq

/-- On the concrete stationary opening this applies to the registered
coefficient of the same feed and slot, including both kinds of departure. -/
theorem registeredCoefficient_lowRest (A : Family B) (key : Live B)
    (G : Feed p (A.table.atKey key)) (z : Slot)
    (hLow : mass key.val z.amount ≤ threshold key.val) (v : x.H.E) :
    ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      BodyPlacement.LowRest x key.val (registeredStationaryCoefficient A key G z v q) := by
  let U := jointContinuation G v z (fun a => PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G v a z)
  let hk := registeredStationaryPolygon_key_memLp A key
  have hEq := PhysicalOrderedCoefficientMap.coefficientIdentity_unique G
    (registeredStationaryCoefficient_identity A key G z v) (coefficient_identity G U hk)
  rw [hEq]
  exact coefficient_lowRest G hLow U hk

/-- The separate manuscript bound on total momentum, with the carrier
momentum fixed at a recoil coordinate. -/
def TotalMomentum (x : Realized c) (s : QG.ScalarModel.BH.IdleLaw.Setting)
    (carry : Space3) (u : x.H.E) : Prop :=
  BodyPlacement.Supported x u (fun _ k _ => ‖carry + Body.momentum c k‖ ≤ 0.02 * r s.1)

private abbrev momentumEvent (s : QG.ScalarModel.BH.IdleLaw.Setting) (carry : Space3) :=
  {q : Space3 | ‖carry + q‖ ≤ 0.02 * r s.1}

private theorem momentumEvent_measurable (s : QG.ScalarModel.BH.IdleLaw.Setting) (carry : Space3) :
    MeasurableSet (momentumEvent s carry) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem totalMomentum_iff_fixed (carry : Space3) (u : x.H.E) :
    TotalMomentum x s carry u ↔ QG.Scalar.Binding.RowMomentum.cut x (momentumEvent s carry) u = u := by
  constructor
  · intro hu
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro n
    filter_upwards [QG.Scalar.Binding.RowMomentum.cut_wave x (momentumEvent_measurable s carry) n u,
      hu n] with k hWave hSupport
    rw [hWave]
    by_cases h : ‖carry + Body.momentum c k‖ ≤ 0.02 * r s.1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (funext fun σ => not_ne_iff.mp (fun hne => h (hSupport σ hne))).symm
  · intro hu n
    have hWave := QG.Scalar.Binding.RowMomentum.cut_wave x (momentumEvent_measurable s carry) n u
    rw [hu] at hWave
    filter_upwards [hWave] with k hWave σ hne
    by_contra h
    rw [ite_eq_right h] at hWave
    exact hne (congrFun hWave σ)

/-- Once the radial key field satisfies the total momentum test, it
belongs to the original emission enclosure. The carrier guard is
already in the integral, and the remaining tests follow from the feed. -/
theorem recoilKey_residual_of_keyMomentum {v : x.H.E} {z : Slot}
    (hLow : mass s z.amount ≤ threshold s) (U : JointContinuation G v z)
    (a : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 volume)
    (hMomentum : ∀ᵐ q ∂frameMomentum P.frame.μ,
      TotalMomentum x s q.2 (recoilKey P (U.transform a) j q)) :
    EmissionSpace.Residual x p s P.frame.μ P.initial P.d.partner G.bodies.τ G.bodies.C
      (recoilKey P (U.transform a) j) := by
  let R := U.transform a
  let L := PhysicalPostCut.afterCut x s 0
  have hL := recoilKey_fixed (fun _ => L) (U.square a)
    ((transform_lowRest G hLow U a).mono fun _ hq => (lowRest_iff_afterCut _).mp hq) j (hk.restrict _)
  refine ⟨recoilKey_memLp P (U.square a) j (hk.restrict _), ?_⟩
  filter_upwards [hL, hMomentum] with q hLq hMq
  by_cases hGuard : ‖q.2‖ ≤ r s.1 ^ (3 / 4 : ℝ)
  · intro n
    have hLowWave := (lowRest_iff_afterCut _).mpr hLq n
    have hMomentumWave := hMq n
    filter_upwards [hLowWave, hMomentumWave] with k hLowWave hMomentumWave σ hne
    exact ⟨hGuard, hMomentumWave σ hne, Or.inl (hLowWave σ hne)⟩
  · have hZero : recoilKey P R j q = 0 := by
      simp only [recoilKey, keyIntegral, guarded, hGuard, ite_false, smul_zero, integral_zero]
    change BodyPlacement.Supported x (recoilKey P R j q) _
    rw [hZero]
    intro n
    let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have hWave : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul] using S.wave_smul n (0 : ℂ) (0 : x.H.E)
    filter_upwards [hWave] with k hWave σ hne
    exact (hne (congrFun hWave σ)).elim

/-- The total momentum test, when supplied on the continued Fourier
field, passes through the actual guarded radial key integral. -/
theorem recoilKey_residual {v : x.H.E} {z : Slot}
    (hLow : mass s z.amount ≤ threshold s) (U : JointContinuation G v z)
    (a : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 volume)
    (hMomentum : ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      TotalMomentum x s q.2.2 (U.transform a q)) :
    EmissionSpace.Residual x p s P.frame.μ P.initial P.d.partner G.bodies.τ G.bodies.C
      (recoilKey P (U.transform a) j) := by
  let M (q : Mat3 × Space3) := QG.Scalar.Binding.RowMomentum.cut x (momentumEvent s q.2)
  have hFixed := recoilKey_fixed M (U.square a)
    (hMomentum.mono fun _ hq => (totalMomentum_iff_fixed _ _).mp hq) j (hk.restrict _)
  exact recoilKey_residual_of_keyMomentum G hLow U a j hk
    (hFixed.mono fun _ hq => (totalMomentum_iff_fixed _ _).mpr hq)

/-- The given enclosure copies realize each summand of the original
signed synthesis on the physical depth-zero polygon chart. Here the
input sign is `(e.1, b)`, as in the actual scalar Fourier sum. -/
theorem forwardKey_placed {v : x.H.E} {z : Slot} {IZ : Iso x.H x.H}
    (D : EmissionSpace.Copies p P.initial G.bodies.τ G.bodies.C P.d P.polygonShapes IZ)
    (hLow : mass s z.amount ≤ threshold s) (U : JointContinuation G v z)
    (e : PartnerFrame.Signs) (b : Bool) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 volume)
    (hMomentum : ∀ᵐ q ∂frameMomentum P.frame.μ,
      TotalMomentum x s q.2 (recoilKey P (U.transform (e.1,b)) j q)) :
    ∃ u, EmissionSpace.Placed x P.polygonChart
      (PhysicalPackedCoefficientSynthesis.keyShape P z e j)
      (recoilKey P (U.transform (e.1,b)) j) u := by
  have hResidual := recoilKey_residual_of_keyMomentum G hLow U (e.1,b) j hk hMomentum
  obtain ⟨u, hu⟩ := D.complete _ hResidual 0 z e j false
  rw [D.original] at hu
  have hShape : EmissionSpace.signed P.polygonShapes P.d z e j false =
      PhysicalPackedCoefficientSynthesis.keyShape P z e j := by
    cases z <;> rfl
  exact ⟨u, hShape ▸ hu⟩

end QG.Scalar.Microscopic.PhysicalOrderedLowResidual
