import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledChart
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledFourier

/-! Separate the exact outside Fourier profiles of the selected scattering term. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition FittedCartesianSymmetry FittedTaylorWickSymmetry QG.Scalar.Fields
open private spinTensor spinDelta trialSignedTail_eq from
  QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialPairEnergyWeights from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

/-- The outside taper, sharp incident annulus and conversion to energy. -/
def einsteinOutsideWeight (c : Constants) (a : Index j) (k : Space3) : ℝ :=
  if k ∈ annulus a then min 1 (Real.sqrt ‖k‖)⁻¹ * Real.sqrt (c.hbar * ‖k‖) else 0

private def einsteinInteriorAssigned (u : Shell (o+1)) (v : Shell (i+1)) : Prop :=
  u 0 ∈ annulus B.2.1 ∧ v 0 ∈ annulus B.2.1 ∧
    ∀ t, signedTail e.val.1 (Fin.tail u) (Fin.tail v) t ∈ annulus (B.2.2 t)

/-- The coefficient of the five interior momenta and all active spins. It uses the selected
scattering form in its installed order. -/
def einsteinInteriorCoefficient (a : Spins (o+2)) (b : Spins (i+2))
    (u : Shell (o+1)) (v : Shell (i+1)) : ℂ :=
  if einsteinInteriorAssigned B e u v then
    spinDelta (a 0) (b 0) *
      trialLocalizedGram (patch L) (fun _ => 1) (pairTaper B.2.1) (u 0) (v 0)
        (a 1) (b 1) *
      column e.val.1 L e.val.2 c j (Fin.tail (Fin.tail a)) (Fin.tail (Fin.tail b))
        (Fin.tail u) (Fin.tail v) *
      ((Real.sqrt (c.hbar * ‖u 0‖) * Real.sqrt (c.hbar * ‖v 0‖) : ℝ) : ℂ)
  else 0

private theorem shellCons_one {n : ℕ} (k : Space3) (u : Shell (n+1)) :
    @Fin.cons _ (fun _ => Space3) k u (1 : Fin (n+2)) = u 0 := by
  rw [← Fin.succ_zero_eq_one, Fin.cons_succ]

private theorem einsteinAssigned_cons (u : Shell (o+1)) (v : Shell (i+1)) (k l : Space3) :
    assigned B e.val.1 (Fin.cons k u, Fin.cons l v) ↔
      k ∈ annulus B.1 ∧ l ∈ annulus B.1 ∧ einsteinInteriorAssigned B e u v := by
  simp only [assigned, einsteinInteriorAssigned, Fin.cons_zero, shellCons_one,
    trialSignedTail_eq, Fin.tail_cons]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- With the two outside momenta separated, the installed kernel is the
product of their weights and the literal selected interior coefficient. -/
theorem einsteinKernel_outsideFactor (hL : 0 < L) (a : Spins (o+2)) (b : Spins (i+2))
    (u : Shell (o+1)) (v : Shell (i+1)) (k l : Space3) :
    (einsteinKernel c B hL e).K a b (Fin.cons k u, Fin.cons l v) =
      (einsteinOutsideWeight c B.1 k : ℂ) * (einsteinOutsideWeight c B.1 l : ℂ) *
        einsteinInteriorCoefficient (c := c) B (L := L) e a b u v := by
  change coefficient B e.val.1 L e.val.2 c a b (Fin.cons k u, Fin.cons l v) = _
  unfold coefficient exteriorWeight einsteinOutsideWeight einsteinInteriorCoefficient
  rw [einsteinAssigned_cons]
  by_cases hcut : k ∈ annulus B.1 ∧ l ∈ annulus B.1 ∧ einsteinInteriorAssigned B e u v
  · obtain ⟨hk, hl, h⟩ := hcut
    rw [ite_eq_left ⟨hk, hl, h⟩, ite_eq_left hk, ite_eq_left hl, ite_eq_left h]
    unfold density spinTensor trialPairEnergyWeights
    simp only [Fin.tail_cons, Fin.cons_zero, shellCons_one, Complex.ofReal_mul]
    simp only [Fin.tail, Fin.succ_zero_eq_one]
    ring
  · rw [ite_eq_right hcut, Complex.ofReal_zero, zero_mul]
    by_cases hk : k ∈ annulus B.1
    · by_cases hl : l ∈ annulus B.1
      · rw [ite_eq_right (fun h => hcut ⟨hk, hl, h⟩), mul_zero]
      · rw [ite_eq_right hl, Complex.ofReal_zero, mul_zero, zero_mul]
    · rw [ite_eq_right hk, Complex.ofReal_zero, zero_mul, zero_mul]

abbrev InteriorChart (s q p n : ℕ) := (Spectator s q × Shell (p+1)) × Shell (n+1)

abbrev interiorChartMeasure (V : Set Space3) (s q p n : ℕ) : Measure (InteriorChart s q p n) :=
  ((spectatorMeasure V s q).prod (volume : Measure (Shell (p+1)))).prod volume

/-- The sum of the remaining incoming momenta minus the outgoing sum. -/
def einsteinInteriorShift {s q p n : ℕ} (z : InteriorChart s q p n) : Space3 :=
  (∑ t, z.2 t) - ∑ t, z.1.2 t

theorem einsteinInteriorShift_measurable (s q p n : ℕ) :
    Measurable (einsteinInteriorShift : InteriorChart s q p n → Space3) :=
  (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_snd).sub
    (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_fst.snd)

private abbrev shiftChart (s q p n : ℕ) :
    InteriorChart s q p n × Space3 ≃ᵐ ExteriorChart s q p × Shell (n+1) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

private theorem shiftChart_preserving (V : Set Space3) (s q p n : ℕ) :
    MeasurePreserving (shiftChart s q p n) ((interiorChartMeasure V s q p n).prod volume)
      ((exteriorChartMeasure V s q p).prod (volume : Measure (Shell (n+1)))) := by
  let μ := (spectatorMeasure V s q).prod (volume : Measure (Shell (p+1)))
  let ν : Measure (Shell (n+1)) := volume
  let ξ : Measure Space3 := volume
  exact ((measurePreserving_prodAssoc μ ξ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ν) (ν := ξ))).comp
      (measurePreserving_prodAssoc μ ν ξ))

variable (x : Realized c)

/-- One exact outside wave with the scattering normalization and the two original
occupation restrictions. The extra incoming band cut is redundant against the selected
kernel and makes the opposite interior measure finite on its support. -/
def einsteinOutsideOutgoing {s q : ℕ} (w : x.H.E) (a : Spins (o+2))
    (z : InteriorChart s q o i × Space3) : ℂ :=
  if z.1.2 ∈ trialLegSet (unitBand j) (i+1) then
    (einsteinOutsideWeight c B.1 z.2 : ℂ) *
      inputWave x.F (unitBand j) w (z.1.1.1, Fin.cons z.2 z.1.1.2) a
  else 0

/-- The second outside wave with the five-leg scattering coefficient attached. The
coefficient is independent of the integrated outside wave vector. -/
def einsteinOutsideIncoming {s q : ℕ} (v : x.H.E) (a : Spins (o+2)) (b : Spins (i+2))
    (z : InteriorChart s q o i × Space3) : ℂ :=
  (einsteinOutsideWeight c B.1 z.2 : ℂ) *
    einsteinInteriorCoefficient (c := c) B (L := L) e a b z.1.1.2 z.1.2 *
    inputWave x.F (unitBand j) v (z.1.1.1, Fin.cons z.2 z.1.2) b

private theorem einsteinExterior_integrableRows {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [SFinite μ] {f : S × Space3 → ℂ} (a : Index j)
    (hf : MemLp f 2 (μ.prod volume)) (hZero : ∀ z, z.2 ∉ annulus a → f z = 0) :
    ∀ᵐ z ∂μ, Integrable (fun k => f (z,k)) := by
  let D := annulus a
  have hD : MeasurableSet D := annulus_measurable a
  have hfin : (volume : Measure Space3) D < ⊤ := by
    refine (measure_mono (s := D) (t := Metric.closedBall 0 (width j)) ?_).trans_lt
      (isCompact_closedBall (0 : Space3) (width j)).measure_lt_top
    exact fun k hk => mem_closedBall_zero_iff.mpr ((annulus_subset_unitBand a hk).2.le)
  let : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,
    (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with z hz hi
  have hRow := (memLp_two_iff_integrable_sq_norm hz).mpr hi
  have hr : Integrable (D.indicator fun k => f (z,k)) :=
    (integrable_indicator_iff hD).2 ((hRow.restrict D).integrable (by norm_num))
  refine hr.congr (ae_of_all _ fun k => ?_)
  by_cases hk : k ∈ D
  · exact indicator_of_mem hk _
  · exact (indicator_of_notMem hk _).trans (hZero (z,k) hk).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- The selected installed matrix is a position pairing provided the
explicit exterior profiles satisfy the measured Plancherel hypotheses. -/
theorem einsteinKernel_slice_position_of_profiles (hL : 0 < L)
    (d s q : ℕ) (v w : x.H.E)
    (hOut : ∀ a : Spins (o+2),
      let F := einsteinOutsideOutgoing B e x (s := s) (q := q) w a

      MemLp F 2 ((interiorChartMeasure (unitBand j) s q o i).prod volume))
    (hIn : ∀ (a : Spins (o+2)) (b : Spins (i+2)),
      let G := einsteinOutsideIncoming B (L := L) e x (s := s) (q := q) v a b

      MemLp G 2 ((interiorChartMeasure (unitBand j) s q o i).prod volume)) :
    ⟪w, (einsteinKernel c B hL e).slice x d (s,q) v⟫_ℂ =
      (trialDividedLadderFactor (2^d) (o+2) (i+2) s : ℂ) *
        ∑ a : Spins (o+2), ∑ b : Spins (i+2),
          ∫ p : Space3, ∫ z : InteriorChart s q o i,
            conj (responseCalibrationInstalledInverseFourier
              (fun k => einsteinOutsideOutgoing B e x w a (z,k)) p) *
              (cis ⟪einsteinInteriorShift z,p⟫_ℝ *
                responseCalibrationInstalledInverseFourier
                  (fun k => einsteinOutsideIncoming B (L := L) e x v a b (z,k)) p)
            ∂interiorChartMeasure (unitBand j) s q o i := by
  let V := unitBand j
  let P := einsteinKernel c B hL e
  let μ := interiorChartMeasure V s q o i
  let ν := exteriorChartMeasure V s q o
  let κ : Measure (Shell (i+1)) := volume
  let O (a : Spins (o+2)) := einsteinOutsideOutgoing B e x (s := s) (q := q) w a
  let I (a : Spins (o+2)) (b : Spins (i+2)) := einsteinOutsideIncoming B (L := L) e x (s := s) (q := q) v a b
  let M (a : Spins (o+2)) (b : Spins (i+2)) (p : InteriorChart s q o i × Space3) :=
    conj (O a p) * I a b (p.1,p.2-einsteinInteriorShift p.1)
  let E := shiftChart s q o i
  have he : MeasurePreserving E (μ.prod volume) (ν.prod κ) := shiftChart_preserving V s q o i
  have hPair (a : Spins (o+2)) (b : Spins (i+2)) :=
    responseCalibration_installedOutside_memLpShiftPair (hOut a) (hIn a b)
      (einsteinExterior_integrableRows B.1 (hOut a) (fun z hz => by
        simp [einsteinOutsideOutgoing, einsteinOutsideWeight, hz]))
      (einsteinExterior_integrableRows B.1 (hIn a b) (fun z hz => by
        simp [einsteinOutsideIncoming, einsteinOutsideWeight, hz]))
      (einsteinInteriorShift_measurable s q o i)
  have hi (a : Spins (o+2)) (b : Spins (i+2)) : Integrable (M a b ∘ E.symm) (ν.prod κ) :=
    (he.symm E).integrable_comp_of_integrable (hPair a b).2.1
  have hEq (a : Spins (o+2)) (b : Spins (i+2)) (y : ExteriorChart s q o) (z : Shell (i+1)) :
      let u := Fin.cons y.2 y.1.2
      let t := Fin.cons (y.2 - ((∑ t, z t) - ∑ t, y.1.2 t)) z
      conj (inputWave x.F V w (y.1.1,u) a) * ((einsteinKernel c B hL e).K a b (u,t) *
        inputWave x.F V v (y.1.1,t) b) = M a b (E.symm (y,z)) := by
    change _ = conj (O a ((y.1,z),y.2)) * I a b ((y.1,z),
      y.2 - ((∑ t, z t) - ∑ t, y.1.2 t))
    dsimp only [O, I, einsteinOutsideOutgoing, einsteinOutsideIncoming]
    by_cases hz : z ∈ trialLegSet (unitBand j) (i+1)
    · simp only [hz, ite_true, map_mul, Complex.conj_ofReal]
      have hFactor := einsteinKernel_outsideFactor B e hL a b y.1.2 z y.2
        (y.2 - ((∑ t, z t) - ∑ t, y.1.2 t))
      refine (congrArg (fun K => conj (inputWave x.F V w (y.1.1, Fin.cons y.2 y.1.2) a) *
        (K * inputWave x.F V v (y.1.1, Fin.cons
          (y.2 - ((∑ t, z t) - ∑ t, y.1.2 t)) z) b)) hFactor).trans ?_
      ring
    · have hz' : (einsteinKernel c B hL e).K a b (Fin.cons y.2 y.1.2,
          Fin.cons (y.2 - ((∑ t, z t) - ∑ t, y.1.2 t)) z) = 0 := by
        by_contra hk
        apply hz
        intro t
        have ht := (P.support a b hk).2 t.succ
        change z t ∈ unitBand j at ht
        exact ht
      refine (congrArg (fun K => conj (inputWave x.F V w (y.1.1, Fin.cons y.2 y.1.2) a) *
        (K * inputWave x.F V v (y.1.1, Fin.cons
          (y.2 - ((∑ t, z t) - ∑ t, y.1.2 t)) z) b)) hz').trans ?_
      simp only [hz, ite_false, map_zero, zero_mul, mul_zero]
  rw [P.slice_outsideChart]
  congr 1
  have hTerm (a : Spins (o+2)) (b : Spins (i+2)) : Integrable
      (fun y : ExteriorChart s q o => ∫ z : Shell (i+1), M a b (E.symm (y,z))) ν :=
    (hi a b).integral_prod_left
  calc
    _ = ∫ y, (∑ a : Spins (o+2), ∑ b : Spins (i+2),
        ∫ z : Shell (i+1), M a b (E.symm (y,z)) ∂κ) ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (hEq a b y)
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hTerm a b))]
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_finsetSum _ (fun b _ => hTerm a b)]
      apply Finset.sum_congr rfl
      intro b _
      change (∫ y, (∫ z, (M a b ∘ E.symm) (y,z) ∂κ) ∂ν) = _
      rw [← integral_prod _ (hi a b)]
      change (∫ z, M a b (E.symm z) ∂(ν.prod κ)) = _
      rw [(he.symm E).integral_comp E.symm.measurableEmbedding (M a b),
        integral_prod _ (hPair a b).2.1]
      exact (hPair a b).2.2.symm

end QG.Scalar.Scattering.ParticleCalibration
