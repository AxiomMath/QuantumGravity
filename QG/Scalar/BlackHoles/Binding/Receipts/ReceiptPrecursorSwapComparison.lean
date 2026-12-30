import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompactPair
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursor
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Laboratory.Resets.ResetOrdinarySplit

/-! Gaussian Weyl integrals and column estimates for the compact precursor comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open QG.Boson QG.Recognition QG.Approximation QG.Scalar.Fields

namespace QG.Scalar.Binding.ReceiptPrecursorSwapComparison

open private packet packet_int factor from QG.Scalar.Fields.Operators.PlaneVacuum
open private resetVolume_pos resetVolume_real from QG.Scalar.Laboratory.Resets.ResetOrdinarySplit
open private modeSplit from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursor
open QG.Scalar.Integration (splitUnitary_pair)

private theorem kernel_integrable {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    {K : PhaseSpace n → ℂ} (hK : Integrable K) (v : H.E) :
    Integrable (fun z => K z • A.W z v) := by
  apply (hK.norm.mul_const ‖v‖).mono'
    (hK.aestronglyMeasurable.smul (A.cont v).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change ‖K z • A.W z v‖ ≤ _
    rw [norm_smul, (A.W z).norm_map]

/-- The strongly integrated Weyl operator for a scalar Lebesgue `L¹` kernel. -/
def weylIntegral {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (K : PhaseSpace n → ℂ) (hK : Integrable K) : Op H := by
  let T : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∫ z, K z • A.W z v
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (kernel_integrable A hK u) (kernel_integrable A hK v)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply, smul_comm (K _) c, integral_smul] }
  refine T.mkContinuous (∫ z, ‖K z‖) fun v => ?_
  change ‖∫ z, K z • A.W z v‖ ≤ (∫ z, ‖K z‖) * ‖v‖
  simpa only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const] using
    norm_integral_le_integral_norm (fun z => K z • A.W z v)

theorem weylIntegral_apply {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (K : PhaseSpace n → ℂ) (hK : Integrable K) (v : H.E) :
    weylIntegral A K hK v = ∫ z, K z • A.W z v := rfl

/-- A polynomially weighted L¹ moment of the common symbol transfers a
pointwise Weyl comparison to the integrated operators on the same vector. -/
theorem weylIntegral_difference {H : Hilbert} {n : ℕ} (A B : PlaneAction H n)
    (K : PhaseSpace n → ℂ) (hK : Integrable K) (v : H.E) (m : ℕ) (ε : ℝ)
    (hMoment : Integrable (fun z => ‖K z‖ * (1 + ‖z‖) ^ m))
    (hW : ∀ z, ‖A.W z v - B.W z v‖ ≤ ε * (1 + ‖z‖) ^ m) :
    ‖weylIntegral A K hK v - weylIntegral B K hK v‖ ≤
      ε * (∫ z, ‖K z‖ * (1 + ‖z‖) ^ m) := by
  rw [weylIntegral_apply, weylIntegral_apply, ← integral_sub (kernel_integrable A hK v)
    (kernel_integrable B hK v)]
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hMoment.const_mul ε)
  exact Eventually.of_forall fun z => by
    rw [← smul_sub, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hW z) (norm_nonneg _)

private theorem volume_ne (n : ℕ) : gVolume 1 n ≠ 0 := by
  rw [← resetVolume_real n]
  exact Complex.ofReal_ne_zero.mpr (resetVolume_pos n).ne'

/-- Gaussian average normalized to the projection onto the full vacuum
multiplicity of the action. -/
def vacuumProjection {H : Hilbert} {n : ℕ} (A : PlaneAction H n) : Op H :=
  (gVolume 1 n)⁻¹ • weylIntegral A (fun z => (weightG 1 z : ℂ))
    ((weightG_int (n := n) one_pos).ofReal)

private theorem vacuumProjection_apply {H : Hilbert} {n : ℕ} (A : PlaneAction H n) (v : H.E) :
    vacuumProjection A v = (gVolume 1 n)⁻¹ • A.average v := rfl

local instance groundComplete {H : Hilbert} {n : ℕ} (A : PlaneAction H n) :
    CompleteSpace A.ground := A.ground_closed.completeSpace_coe

/-- The Gaussian integral really is the orthogonal projection, with the
normalization and the full spectator space of the Weyl representation. -/
theorem vacuumProjection_eq {H : Hilbert} {n : ℕ} (A : PlaneAction H n) :
    vacuumProjection A = A.ground.starProjection := by
  ext v
  symm
  apply A.ground.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [vacuumProjection_apply]
    exact A.ground.smul_mem _ (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))
  · intro u hu
    rw [inner_eq_zero_symm]
    have hd (y : H.E) : ⟪A.average y, v - vacuumProjection A v⟫_ℂ = 0 := by
      have h := factor A y v 0
      rw [A.zero, show weightG 1 (0 : PhaseSpace n) = 1 by simp [weightG], Complex.ofReal_one,
        one_mul] at h
      have h' : ⟪A.average y, v⟫_ℂ = ⟪y, A.average v⟫_ℂ := by
        change ⟪∫ z, packet A y z, v⟫_ℂ = ⟪y, ∫ z, packet A v z⟫_ℂ
        let E := LinearIsometryEquiv.neg ℝ (E := PhaseSpace n)
        have hneg := E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding (fun z => ⟪packet A y z, v⟫_ℂ)
        change (∫ z, ⟪packet A y (-z),v⟫_ℂ) = _ at hneg
        rw [inner_integral_first (H := H) (packet_int A y), ← integral_inner (packet_int A v), ← hneg]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [packet, inner_smul_left, inner_smul_right, Complex.conj_ofReal, A.undo,
          neg_neg, weightG, norm_neg]
      have h'' : ⟪A.average y, A.average v⟫_ℂ = gVolume 1 n * ⟪y, A.average v⟫_ℂ := by
        rw [h]
        change _ = _ * ⟪y, ∫ z, packet A v z⟫_ℂ
        rw [← integral_inner (packet_int A v), ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => by
          simp only [packet, inner_smul_right]; ring)
      rw [inner_sub_right, vacuumProjection_apply, inner_smul_right, h', h'', ← mul_assoc,
        inv_mul_cancel₀ (volume_ne n), one_mul, sub_self]
    exact closure_minimal (s := (LinearMap.range A.average : Set H.E))
      (t := {u | ⟪u, v - vacuumProjection A v⟫_ℂ = 0})
      (fun _ ⟨y, hy⟩ => hy ▸ hd y) (isClosed_eq (by fun_prop) continuous_const) hu

/-- A two-sided Weyl translate of the vacuum matrix unit is a single
Gaussian Weyl integral, with explicit translated argument and phase. -/
theorem translatedVacuum_apply {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (s t : PhaseSpace n) (v : H.E) :
    A.W s (vacuumProjection A (A.W t v)) =
      (gVolume 1 n)⁻¹ • ∫ z, ((weightG 1 z : ℂ) *
        phase 1 ⟪quarter z, t⟫_ℝ * phase 1 ⟪quarter s, z + t⟫_ℝ) • A.W (s + (z + t)) v := by
  rw [vacuumProjection_apply, map_smul]
  change _ • (unitaryOp (A.W s)) (∫ z, packet A (A.W t v) z) = _
  rw [← (unitaryOp (A.W s)).integral_comp_comm (packet_int A (A.W t v))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change A.W s (packet A (A.W t v) z) = _
  simp only [packet, map_smul, A.mul, smul_smul]

private theorem gaussian_moment {n : ℕ} (m : ℕ) :
    Integrable (fun z : PhaseSpace n => weightG 1 z * (1 + ‖z‖) ^ m) := by
  apply (exp_weight_int (n := n) one_pos (m : ℝ)).mono'
    (((weightG_continuous (n := n) 1).mul (by fun_prop)).aestronglyMeasurable)
  refine Eventually.of_forall fun z => ?_
  change ‖weightG 1 z * (1 + ‖z‖) ^ m‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (weightG_pos 1 z).le (by positivity))]
  apply mul_le_mul_of_nonneg_left _ (weightG_pos 1 z).le
  change (1 + ‖z‖) ^ m ≤ Real.exp ((m : ℝ) * ‖z‖)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ‖z‖) m

/-- The comparison of two translated vacuum matrix units uses only Weyl
vectors on the original input, even when the two vacuum spaces differ. -/
theorem translatedVacuum_difference {H : Hilbert} {n : ℕ} (A B : PlaneAction H n)
    (s t : PhaseSpace n) (v : H.E) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hW : ∀ z, ‖A.W z v - B.W z v‖ ≤ ε * (1 + ‖z‖) ^ m) :
    ‖A.W s (vacuumProjection A (A.W t v)) - B.W s (vacuumProjection B (B.W t v))‖ ≤
      ‖(gVolume 1 n)⁻¹‖ * (ε * (1 + ‖s‖ + ‖t‖) ^ m) *
        (∫ z : PhaseSpace n, weightG 1 z * (1 + ‖z‖) ^ m) := by
  let K := fun z : PhaseSpace n => (weightG 1 z : ℂ) *
    phase 1 ⟪quarter z, t⟫_ℝ * phase 1 ⟪quarter s, z + t⟫_ℝ
  have hK (z : PhaseSpace n) : ‖K z‖ = weightG 1 z := by
    simp [K, phase_temp, Complex.norm_exp, Complex.mul_re, (weightG_pos 1 z).le]
  have hcont : Continuous K := by
    unfold K
    simp_rw [phase_temp]
    have hgauss := weightG_continuous (n := n) 1
    let T : PhaseSpace n →L[ℝ] PhaseSpace n :=
      (quarter : PhaseSpace n →ₗ[ℝ] PhaseSpace n).mkContinuous 1 (fun z => by simp)
    have hquarter : Continuous (quarter : PhaseSpace n →ₗ[ℝ] PhaseSpace n) := T.continuous
    fun_prop
  have hintegrable (C : PlaneAction H n) : Integrable (fun z => K z • C.W (s + (z + t)) v) := by
    apply ((weightG_int (n := n) one_pos).mul_const ‖v‖).mono'
      (hcont.smul ((C.cont v).comp (by fun_prop))).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖K z • C.W (s + (z + t)) v‖ ≤ _
      rw [norm_smul, (C.W _).norm_map, hK]
  have hcoord (z : PhaseSpace n) : 1 + ‖s + (z + t)‖ ≤ (1 + ‖s‖ + ‖t‖) * (1 + ‖z‖) := by
    have ha := norm_add_le s (z + t)
    have hb := norm_add_le z t
    nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg z),
      mul_nonneg (norm_nonneg t) (norm_nonneg z)]
  have hbound (z : PhaseSpace n) :
      ‖K z • A.W (s + (z + t)) v - K z • B.W (s + (z + t)) v‖ ≤
        (ε * (1 + ‖s‖ + ‖t‖) ^ m) * (weightG 1 z * (1 + ‖z‖) ^ m) := by
    rw [← smul_sub, norm_smul, hK]
    calc
      _ ≤ weightG 1 z * (ε * (1 + ‖s + (z + t)‖) ^ m) :=
        mul_le_mul_of_nonneg_left (hW _) (weightG_pos 1 z).le
      _ ≤ weightG 1 z * (ε * ((1 + ‖s‖ + ‖t‖) * (1 + ‖z‖)) ^ m) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hcoord z) _) hε)
          (weightG_pos 1 z).le
      _ = _ := by rw [mul_pow]; ring
  rw [translatedVacuum_apply, translatedVacuum_apply]
  change ‖(gVolume 1 n)⁻¹ • (∫ z, K z • A.W (s + (z + t)) v) -
    (gVolume 1 n)⁻¹ • (∫ z, K z • B.W (s + (z + t)) v)‖ ≤ _
  rw [← smul_sub, norm_smul, ← integral_sub (hintegrable A) (hintegrable B), mul_assoc,
    ← integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le ((gaussian_moment m).const_mul _) (Eventually.of_forall hbound))
    (norm_nonneg _)

private theorem ordinary_phase_price (f d : Amp) (hf : Amplitude f) (hd : Amplitude d) :
    ‖ordinaryPhase f d - 1‖ ≤ normAmp f * normAmp d := by
  calc
    _ ≤ |(pairAmp f d).im| := by
      simpa [ordinaryPhase, neg_mul, ← mul_neg, abs_neg, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(pairAmp f d).im))
    _ ≤ _ := (Complex.abs_im_le_norm _).trans (pair_bound hf hd)

/-- Weyl telescoping on the entering vector. Only the displacement of the
label difference needs a column estimate. -/
theorem ordinaryWeyl_difference {H : Hilbert} (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (v : H.E) :
    ‖S.displacement f v - S.displacement g v‖ ≤
      ‖S.displacement (f - g) v - v‖ + normAmp g * normAmp (f - g) * ‖v‖ := by
  let d := f - g
  let P := ordinaryPhase g d
  have hPd : ‖P‖ = 1 := by simp [P, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  have hd : Amplitude d := amplitude_sub hf hg
  have hW := S.displacement_mul hg hd v
  rw [show g + d = f by dsimp [d]; abel] at hW
  change _ = P • S.displacement f v at hW
  calc
    _ = ‖P • (S.displacement f v - S.displacement g v)‖ := by rw [norm_smul, hPd, one_mul]
    _ = ‖S.displacement g (S.displacement d v - v) - (P - 1) • S.displacement g v‖ := by
      rw [smul_sub, ← hW, map_sub, sub_smul, one_smul]
      abel_nf
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [(S.displacement g).norm_map, norm_smul, (S.displacement g).norm_map]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (ordinary_phase_price g d hg hd) (norm_nonneg v)) _

/-- On an entering free-energy graph column the displacement comparison is
linear in the weighted difference, plus the elementary Weyl phase cost. -/
theorem ordinaryWeyl_difference_graph {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ {f g : Amp}, Amplitude f → Amplitude g →
      Amplitude (weightAmp (labelWeight 1) (f - g)) → ∀ {v z : H.E},
      Graph ((S.fock h).energy.power 1) v z →
      ‖S.displacement f v - S.displacement g v‖ ≤
        C * normAmp (weightAmp (labelWeight 1) (f - g)) * ‖z‖ +
          normAmp g * normAmp (f - g) * ‖v‖ := by
  obtain ⟨C, hC, hp⟩ := marked_ordinary_displacement_price S hh
  refine ⟨C, hC, fun {f g} hf hg hw {v z} hv => (ordinaryWeyl_difference S hf hg v).trans ?_⟩
  exact add_le_add_left (hp (amplitude_sub hf hg) hw hv) _

private theorem coherent_vacuum_distance {H : Hilbert} (S : Sectors H) {g : Amp} (hg : Amplitude g) :
    ‖S.displacement g S.vac - S.vac‖ ≤ normAmp g := by
  have h := S.displacement_expect hg
  change ⟪S.vac, S.displacement g S.vac⟫_ℂ = _ at h
  have hre : (⟪S.vac, S.displacement g S.vac⟫_ℂ).re =
      Real.exp (-(normAmp g)^2/2) := by
    rw [h, pair_norm_sq hg]
    have harg : -((normAmp g : ℝ) : ℂ)^2 / 2 =
        ((-(normAmp g)^2/2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ),
    (S.displacement g).norm_map, S.vac_norm, RCLike.re_to_complex, hre]
  change 1 ^ 2 - 2 * Real.exp (-(normAmp g)^2/2) + 1 ^ 2 ≤ (normAmp g)^2
  linarith [Real.add_one_le_exp (-(normAmp g)^2/2)]

private theorem ordinaryWeyl_commutator {H : Hilbert} (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (v : H.E) :
    ‖S.displacement f (S.displacement g v) - S.displacement g (S.displacement f v)‖ ≤
      2 * (normAmp f * normAmp g) * ‖v‖ := by
  rw [S.displacement_mul hf hg, S.displacement_mul hg hf, add_comm g f, ← sub_smul,
    norm_smul, (S.displacement _).norm_map]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  have h₁ := ordinary_phase_price f g hf hg
  have h₂ := ordinary_phase_price g f hg hf
  calc
    _ = ‖(ordinaryPhase f g - 1) - (ordinaryPhase g f - 1)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add h₁ (by rwa [mul_comm] at h₂))

/-- Ordinary Weyl vectors on a coherent entering column depend linearly on the
unweighted amplitude difference. The constants exhibit both scalar Weyl phases. -/
theorem ordinaryWeyl_difference_coherent {H : Hilbert} (S : Sectors H) {f g k : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hk : Amplitude k) :
    ‖S.displacement f (S.displacement k S.vac) - S.displacement g (S.displacement k S.vac)‖ ≤
      (1 + 2 * normAmp k + normAmp g) * normAmp (f - g) := by
  let d := f - g
  have hd : Amplitude d := amplitude_sub hf hg
  have hb := ordinaryWeyl_difference S hf hg (S.displacement k S.vac)
  rw [(S.displacement k).norm_map, S.vac_norm, mul_one] at hb
  refine hb.trans ?_
  change ‖S.displacement d (S.displacement k S.vac) - S.displacement k S.vac‖ +
    normAmp g * normAmp d ≤ _
  have h₁ := ordinaryWeyl_commutator S hd hk S.vac
  rw [S.vac_norm, mul_one] at h₁
  have h₂ := coherent_vacuum_distance S hd
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (S.displacement d (S.displacement k S.vac)) (S.displacement k (S.displacement d S.vac))
    (S.displacement k S.vac)
  rw [← map_sub (S.displacement k), (S.displacement k).norm_map] at htriangle
  calc
    _ ≤ (2 * (normAmp d * normAmp k) + normAmp d) + normAmp g * normAmp d :=
      add_le_add_left (htriangle.trans (add_le_add h₁ h₂)) _
    _ = _ := by dsimp [d]; ring

/-- To use the ordinary free-energy bound on the physical plane one needs
the implementing unitary to intertwine the particular compact labels. This
conclusion is in the Hilbert norm, with the free-energy graph on the input. -/
theorem physicalWeyl_difference_graph {c : Constants} {x : Realized c} (w : Field x)
    (S : Sectors x.H) (T : Unitary x.H x.H) {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ {f g : Amp}, Amplitude f → Amplitude g →
      Amplitude (weightAmp (labelWeight 1) (f - g)) →
      (∀ u, w.W f (T u) = T (S.displacement f u)) →
      ∀ {v z : x.H.E}, Graph ((S.fock h).energy.power 1) v z →
      ‖w.W f (T v) - T (S.displacement g v)‖ ≤
        C * normAmp (weightAmp (labelWeight 1) (f - g)) * ‖z‖ +
          normAmp g * normAmp (f - g) * ‖v‖ := by
  obtain ⟨C, hC, hPrice⟩ := ordinaryWeyl_difference_graph S hh
  refine ⟨C, hC, fun {f g} hf hg hw hT {v z} hv => ?_⟩
  rw [hT, ← map_sub T, T.norm_map]
  exact hPrice hf hg hw hv

section ColumnSwap

open QG.Oscillator
open ReceiptPrecursorCompactPair (exchange exchange_action)
open private column_total ground_invariant copy_commutes exchange_involutive support_smul from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompactPair

variable {H : Hilbert}

/-- The exchange has sign `σ` on the two exchanged levels and fixes all
other levels. The choice `σ = -1` corrects the occupied column phase. -/
def exchangeSign (σ : ℂ) (i : Occupation 1) : ℂ :=
  if i = 0 ∨ i = (fun _ => 2) then σ else 1

/-- Extend the signed occupation permutation to the full Hilbert space. -/
theorem signed_exchange_exists (F : Columns H (Occupation 1)) :
    ∃ U : Unitary H H, ∀ i v, U (F.V i v) = exchangeSign (-1) i • F.V (exchange i) v := by
  let g := fun p : QG.Oscillator.Occupation 1 × F.rem.E => exchangeSign (-1) p.1 • F.V (exchange p.1) p.2
  have hnorm (i : Occupation 1) : conj (exchangeSign (-1) i) * exchangeSign (-1) i = 1 := by
    unfold exchangeSign
    split_ifs <;> simp
  have ht : Total g := by
    apply (totalSpan _).mpr
    apply F.total.mono
    apply Submodule.span_mono
    intro u hu
    obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.mp hu
    let j := exchange.symm i
    refine ⟨(j, conj (exchangeSign (-1) j) • v), ?_⟩
    change exchangeSign (-1) j • F.V (exchange j) (conj (exchangeSign (-1) j) • v) = _
    rw [map_smul, smul_smul, mul_comm, hnorm, one_smul]
    simp [j]
  have hg : Matrix.gram ℂ (fun p : QG.Oscillator.Occupation 1 × F.rem.E => F.V p.1 p.2) = Matrix.gram ℂ g := by
    ext p q
    rcases p with ⟨i,v⟩
    rcases q with ⟨j,w⟩
    simp only [Matrix.gram_apply, g, inner_smul_left, inner_smul_right]
    by_cases hij : i = j
    · subst j
      rw [(F.V i).inner_map_map, (F.V (exchange i)).inner_map_map, ← mul_assoc, mul_comm (exchangeSign (-1) i), hnorm, one_mul]
    · rw [F.orthogonal i j hij, F.orthogonal _ _ (fun h => hij (exchange.injective h)), mul_zero, mul_zero]

  obtain ⟨U, hU⟩ := totalEquiv (column_total F) ht hg
  exact ⟨U, fun i v => hU (i,v)⟩

private def columnDifference (F : Columns H (Occupation 1)) (σ : ℂ) : F.rem.E →L[ℂ] H.E :=
  (F.V 0).toContinuousLinearMap - σ • (F.V (fun _ => 2)).toContinuousLinearMap

private theorem column_adjoint (F : Columns H (Occupation 1)) (i j : Occupation 1) (v : F.rem.E) :
    (F.V i).toContinuousLinearMap.adjoint (F.V j v) = (if i = j then v else 0) := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪F.V i u, F.V j v⟫_ℂ = _
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, (F.V i).inner_map_map]
  · rw [ite_eq_right h, F.orthogonal i j h, inner_zero_right]

/-- On a full occupation decomposition the swap is identity minus the
lift of the single rank-one matrix built from the difference of its two columns. -/
theorem exchange_eq_columnDifference (F : Columns H (Occupation 1)) (U : Unitary H H)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hU : ∀ i v, U (F.V i v) = exchangeSign σ i • F.V (exchange i) v) :
    unitaryOp U = 1 - (columnDifference F σ).comp (columnDifference F σ).adjoint := by
  apply onTotal (column_total F)
  rintro ⟨i,v⟩
  change U (F.V i v) = _
  rw [hU]
  have h02 : (0 : Occupation 1) ≠ (fun _ => 2) := by
    intro h
    have h' := congrFun h 0
    simp at h'
  change exchangeSign σ i • F.V (exchange i) v =
    F.V i v - columnDifference F σ ((columnDifference F σ).adjoint (F.V i v))
  simp only [columnDifference, map_sub, map_smulₛₗ, sub_apply, smul_apply,
    RingHom.id_apply, column_adjoint, LinearIsometry.coe_toContinuousLinearMap]
  rcases eq_or_ne i 0 with rfl | h0
  · simp [exchangeSign, exchange_action.1, h02.symm, sub_sub_cancel]
  rcases eq_or_ne i (fun _ => 2) with rfl | h2
  · rcases hσ with hσ | hσ
    · simp [hσ, exchangeSign, exchange_action.2.1, h02]
    · simp [hσ, exchangeSign, exchange_action.2.1, h02]
  simp [exchangeSign, h0, h2, exchange_action.2.2 i h0 h2, Ne.symm h0, Ne.symm h2]

variable {K : Hilbert} (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))
  (ht : Total (ket one_pos B J))

/-- The signed swap commutes with every bounded operator that commutes
with the physical Weyl plane. Applied to the outside algebra this supplies locality. -/
theorem signed_exchange_commutes (A : PlaneAction H (1 + 0)) (U : Unitary H H)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) =
      exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    (D : Op H) (hD : ∀ z, Commute D (unitaryOp (A.W z))) : Commute (unitaryOp U) D := by
  show (unitaryOp U).comp D = D.comp (unitaryOp U)
  apply onTotal (column_total (A.columns B J ht))
  rintro ⟨i,v⟩
  let u : (A.columns B J ht).rem.E :=
    (⟨D v.val, ground_invariant A D hD _ v.property⟩ : A.spectator.E)
  have h (l : Occupation 1) : D ((A.columns B J ht).V l v) = (A.columns B J ht).V l u :=
    copy_commutes A B J ht D hD v _
  change U (D ((A.columns B J ht).V i v)) = D (U ((A.columns B J ht).V i v))
  rw [h, hU, hU, map_smul, h]

/-- The phase-corrected swap is local in the same closed ball and is an
involution on the full physical Hilbert space. -/
theorem local_signed_exchange {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (Harm : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hp : ReceiptPrecursorCompactPair.rawPairing c Harm hθ hR ≠ 0) :
    let A := physicalPlane a S b hx w (ReceiptPrecursorCompactPair.canonical_shift c Harm hθ hR hp)
    ∃ U : Unitary x.H x.H,
      unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
      Function.Involutive U ∧ ∀ i v, U ((A.columns B J ht).V i v) =
        exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v := by
  let q := ReceiptPrecursorCompactPair.canonicalPosition c Harm hθ hR
  let p := ReceiptPrecursorCompactPair.canonicalMomentum c Harm hθ hR
  let A := physicalPlane a S b hx w (ReceiptPrecursorCompactPair.canonical_shift c Harm hθ hR hp)
  let F := A.columns B J ht
  obtain ⟨U, hU⟩ := signed_exchange_exists F
  refine ⟨U, ?_, ?_, hU⟩
  · intro D hD
    apply signed_exchange_commutes B J ht A U hU D
    intro z
    obtain ⟨hQ, _, _, hP⟩ := ReceiptPrecursorCompactPair.canonical_data_support c Harm hθ hR
    let ℓ : Label := (z.fst 0 • q.1, z.snd 0 • p.2)
    have hℓ : ℓ = z.fst 0 • q + z.snd 0 • p := by
      simp [ℓ, q, p, ReceiptPrecursorCompactPair.canonicalPosition,
        ReceiptPrecursorCompactPair.canonicalMomentum, ReceiptPrecursorCompact.positionLabel,
        ReceiptPrecursorCompact.momentumLabel]
    have hkick : A.W z = x.kick ℓ := by
      change w.W (planeAmp (fun _ => amplitude c.hbar q) (fun _ => amplitude c.hbar p) z) = _
      rw [← w.extend, hℓ, amplitude_add_label, amplitude_smul_label, amplitude_smul_label]
      simp [planeAmp]
    rw [hkick]
    exact hD _ (Or.inl ⟨ℓ, support_smul hQ _, support_smul hP _, rfl⟩)
  · have he : (unitaryOp U).comp (unitaryOp U) = (1 : Op x.H) := by
      apply onTotal (column_total F)
      rintro ⟨i,v⟩
      change U (U (F.V i v)) = F.V i v
      rw [hU, map_smul, hU, smul_smul, exchange_involutive]
      rcases eq_or_ne i 0 with rfl | h0
      · simp [exchangeSign, exchange_action.1]
      rcases eq_or_ne i (fun _ => 2) with rfl | h2
      · simp [exchangeSign, exchange_action.2.1]
      simp [exchangeSign, h0, h2, exchange_action.2.2 i h0 h2]
    exact DFunLike.congr_fun he

/-- The coordinate used by the reference number columns is `i` times the
ordinary coherent coordinate, with the phase point convention of `PlaneAction`. -/
theorem reference_waveSlot_phase (z : Label) :
    waveSlot B z 0 = Complex.I *
      ((PlaneAction.point B z).fst 0 + Complex.I * ((PlaneAction.point B z).snd 0 : ℝ)) := by
  change (B.project z.1 0 : ℂ) + Complex.I * (B.project z.2 0 : ℂ) =
    Complex.I * ((B.project z.2 0 : ℂ) + Complex.I * (-(B.project z.1 0) : ℝ))
  simp only [Complex.ofReal_neg, mul_neg, mul_add]
  rw [← mul_assoc, Complex.I_mul_I]
  ring

/-- The phase of the reference occupation-two coefficient is the negative
of the square of the ordinary normalized coherent coordinate. -/
theorem reference_two_phase (z : Label) :
    (Real.sqrt 2 : ℂ) * projectionCoeff one_pos B J z (fun _ => 2) =
      -(((PlaneAction.point B z).fst 0 + Complex.I * ((PlaneAction.point B z).snd 0 : ℝ)) /
        (Real.sqrt 2 : ℂ)) ^ 2 * projectionCoeff one_pos B J z 0 := by
  let o : QG.Oscillator.Occupation (1 + 0) := QG.Oscillator.step 0
  have ho : o + QG.Oscillator.step 0 = (fun _ => 2) := by
    ext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    norm_num [o]
  have h₀ := projection_step one_pos B J z 0 0
  have h₁ := projection_step one_pos B J z o 0
  rw [zero_add] at h₀
  rw [ho] at h₁
  have h := calc
    normalization 1 0 0 * normalization 1 o 0 * projectionCoeff one_pos B J z (fun _ => 2) =
        normalization 1 0 0 * (normalization 1 o 0 * projectionCoeff one_pos B J z (fun _ => 2)) := by ring
    _ = waveSlot B z 0 * (normalization 1 0 0 * projectionCoeff one_pos B J z o) := by rw [h₁]; ring
    _ = waveSlot B z 0 ^ 2 * projectionCoeff one_pos B J z 0 := by rw [h₀]; ring
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
  have hs' : (Real.sqrt (1 / 2) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [normalization, QG.Oscillator.scale, Pi.zero_apply, Nat.cast_zero, zero_add,
    Real.sqrt_one, Complex.ofReal_one, mul_one, o, step_self, Nat.cast_one] at h
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
  rw [reference_waveSlot_phase B z, mul_pow, Complex.I_sq] at h
  have hp : 2 * (Real.sqrt (1 / 2) : ℂ) * (2 * (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt 2 : ℂ)) =
      2 * (Real.sqrt 2 : ℂ) := by
    calc
      _ = 4 * (Real.sqrt (1 / 2) : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) := by ring
      _ = _ := by rw [hs']; ring
  rw [hp] at h
  rw [div_pow, hs]
  linear_combination h / 2

/-- The second Hermite coefficient differs by `-1` from the second
coefficient of the ordinary precursor's normalized memory chart. -/
theorem reference_two_eq_neg_memory (z : Label) :
    let ζ : ℂ := ((PlaneAction.point B z).fst 0 + Complex.I * ((PlaneAction.point B z).snd 0 : ℝ)) /
      (Real.sqrt 2 : ℂ)
    projectionCoeff one_pos B J z (fun _ => 2) =
      -(projectionCoeff one_pos B J z 0 *
        ⟪ReceiptApparatus.basis 1 (fun _ => 2),
          ReceiptOrdinaryExchange.memoryCoherent (ReceiptApparatus.basis 1) (fun _ => ζ)⟫_ℂ) := by
  dsimp only
  rw [ReceiptOrdinaryExchange.memoryCoherent_coefficient, Fin.prod_univ_one]
  norm_num [Nat.factorial]
  have h := reference_two_phase B J z
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply (mul_left_cancel₀ hne)
  rw [h]
  field_simp

include ht in
/-- A unitary realizing the indicated ordinary coherent chart fixes the
vacuum phase and reverses the occupation-two phase. -/
theorem reference_memory_chart_phases (T : Unitary K (ReceiptApparatus.Memory 1))
    (hT : ∀ z, let ζ : ℂ := ((PlaneAction.point B z).fst 0 +
        Complex.I * ((PlaneAction.point B z).snd 0 : ℝ)) / (Real.sqrt 2 : ℂ)
      T (ket one_pos B J z) = projectionCoeff one_pos B J z 0 •
        ReceiptOrdinaryExchange.memoryCoherent (ReceiptApparatus.basis 1) (fun _ => ζ)) :
    T (occupationBasis one_pos J 0) = ReceiptApparatus.basis 1 0 ∧
    T (occupationBasis one_pos J (fun _ => 2)) = -ReceiptApparatus.basis 1 (fun _ => 2) := by
  constructor
  · apply T.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    apply eqByTotal ht
    intro z
    suffices he : ⟪occupationBasis one_pos J 0, ket one_pos B J z⟫_ℂ =
        ⟪T.symm (ReceiptApparatus.basis 1 0), ket one_pos B J z⟫_ℂ by
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
    rw [← T.inner_map_map (T.symm (ReceiptApparatus.basis 1 0)) (ket one_pos B J z)]
    rw [LinearIsometryEquiv.apply_symm_apply, hT, inner_smul_right,
      ReceiptOrdinaryExchange.memoryCoherent_coefficient, Fin.prod_univ_one]
    simp only [Pi.zero_apply, pow_zero,
      Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one, mul_one]
    rw [projectionCoeff, HilbertBasis.repr_apply_apply]
  · apply T.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    apply eqByTotal ht
    intro z
    suffices he : ⟪occupationBasis one_pos J (fun _ => 2), ket one_pos B J z⟫_ℂ =
        ⟪T.symm (-ReceiptApparatus.basis 1 (fun _ => 2)), ket one_pos B J z⟫_ℂ by
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
    rw [← T.inner_map_map (T.symm (-ReceiptApparatus.basis 1 (fun _ => 2))) (ket one_pos B J z)]
    rw [LinearIsometryEquiv.apply_symm_apply, hT, inner_neg_left, inner_smul_right]
    have h := reference_two_eq_neg_memory B J z
    rw [projectionCoeff, HilbertBasis.repr_apply_apply] at h
    exact h

/-- In a memory chart with the verified vacuum and occupation-two phases,
the actual dated mode swap has the signed action on the Hermite basis. -/
theorem dated_modeSwap_signed (T : Unitary K (ReceiptApparatus.Memory 1))
    (h₀ : T (occupationBasis one_pos J 0) = ReceiptApparatus.basis 1 0)
    (h₂ : T (occupationBasis one_pos J (fun _ => 2)) = -ReceiptApparatus.basis 1 (fun _ => 2))
    (i : QG.Oscillator.Occupation 1) :
    ReceiptPrecursor.modeSwap (T (occupationBasis one_pos J i)) =
      exchangeSign (-1) i • T (occupationBasis one_pos J (exchange i)) := by
  rcases eq_or_ne i 0 with rfl | hi₀
  · rw [exchange_action.1, h₀, h₂, ReceiptPrecursor.modeSwap_vacuum]
    simp [exchangeSign]
    rfl
  rcases eq_or_ne i (fun _ => 2) with rfl | hi₂
  · have h := ReceiptPrecursor.modeSwap_two
    change ReceiptPrecursor.modeSwap (ReceiptApparatus.basis 1 (fun _ => 2)) =
      ReceiptApparatus.basis 1 0 at h
    rw [exchange_action.2.1, h₀, h₂, map_neg, h]
    simp [exchangeSign]
  rw [exchange_action.2.2 i hi₀ hi₂]
  simp only [exchangeSign, hi₀, hi₂, or_self, ite_false, one_smul]
  apply ReceiptPrecursor.modeSwap_fixes_orthogonal
  · rw [← h₀, T.inner_map_map]
    exact (occupationBasis one_pos J).orthonormal.2 (Ne.symm hi₀)
  · have h : ⟪-ReceiptApparatus.basis 1 (fun _ => 2), T (occupationBasis one_pos J i)⟫_ℂ = 0 := by
      rw [← h₂, T.inner_map_map]
      exact (occupationBasis one_pos J).orthonormal.2 (Ne.symm hi₂)
    rw [inner_neg_left, neg_eq_zero] at h
    exact h

/-- The installed ordinary precursor acts as the signed exchange as soon
as the coherent chart and spectator product agree with the ordinary plane.
The product hypothesis states exactly the required equality of carrier columns. -/
theorem ordinary_precursor_signed_of_chart (A : PlaneAction H (1 + 0)) {h : ℝ}
    (F : Fock H h) (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1)
    (T : Unitary K (ReceiptApparatus.Memory 1))
    (h₀ : T (occupationBasis one_pos J 0) = ReceiptApparatus.basis 1 0)
    (h₂ : T (occupationBasis one_pos J (fun _ => 2)) = -ReceiptApparatus.basis 1 (fun _ => 2))
    (r : A.spectator.E → (QG.Scalar.Laboratory.faceRemainderFock F (fun _ : Fin 1 => a) Finset.univ).E)
    (hChart : ∀ v u, A.copy B J v u = (modeSplit F a ha hn).pair
      ((ReceiptPrecursor.modeChart F a ha hn).symm (T u)) (r v)) :
    ∀ i v, ReceiptPrecursor.precursor F a ha hn ((A.columns B J ht).V i v) =
      exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v := by
  intro i v
  change A.spectator.E at v
  change ReceiptPrecursor.precursor F a ha hn (A.copy B J v (occupationBasis one_pos J i)) =
    exchangeSign (-1) i • A.copy B J v (occupationBasis one_pos J (exchange i))
  rw [hChart, hChart, ReceiptPrecursor.precursor, splitUnitary_pair]
  change (modeSplit F a ha hn).pair
    ((ReceiptPrecursor.modeChart F a ha hn).symm (ReceiptPrecursor.modeSwap
      ((ReceiptPrecursor.modeChart F a ha hn) ((ReceiptPrecursor.modeChart F a ha hn).symm
        (T (occupationBasis one_pos J i)))))) (r v) = _
  rw [LinearIsometryEquiv.apply_symm_apply, dated_modeSwap_signed J T h₀ h₂ i, map_smul]
  change QG.Witness.pairWith (modeSplit F a ha hn) (r v) (_ • _) = _
  rw [map_smul]
  rfl

include ht in
private theorem copy_norm (A : PlaneAction H (1 + 0)) (x : K.E) (u : A.spectator.E) :
    ‖A.copy B J u x‖ = ‖x‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg u))).mp
  have h := A.copy_inner B J ht u u x x
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  rw [mul_pow]
  exact_mod_cast h

private def copySlot (A : PlaneAction H (1 + 0)) (x : K.E) : A.spectator.E →L[ℂ] H.E :=
  ({ toFun := fun u => A.copy B J u x
     map_add' := fun u v => by rw [A.copy_add B J ht, add_apply]
     map_smul' := fun r u => by rw [A.copy_smul B J ht, smul_apply, RingHom.id_apply] }
    : A.spectator.E →ₗ[ℂ] H.E).mkContinuous ‖x‖ (fun u => (copy_norm B J ht A x u).le)

private theorem copySlot_apply (A : PlaneAction H (1 + 0)) (x : K.E) (u : A.spectator.E) :
    copySlot B J ht A x u = A.copy B J u x := rfl

private theorem copySlot_sub (A : PlaneAction H (1 + 0)) (x y : K.E) :
    copySlot B J ht A (x - y) = copySlot B J ht A x - copySlot B J ht A y := by
  ext u
  simp only [copySlot_apply, map_sub, sub_apply]

private theorem copySlot_norm (A : PlaneAction H (1 + 0)) (x : K.E) :
    ‖copySlot B J ht A x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  exact (copy_norm B J ht A x u).le

private def oscillatorDifference (σ : ℂ) : K.E :=
  occupationBasis one_pos J 0 - σ • occupationBasis one_pos J (fun _ => 2)

private theorem columnDifference_eq (A : PlaneAction H (1 + 0)) (σ : ℂ) :
    columnDifference (A.columns B J ht) σ = copySlot B J ht A (oscillatorDifference J σ) := by
  ext v
  change A.copy B J v (occupationBasis one_pos J 0) -
    σ • A.copy B J v (occupationBasis one_pos J (fun _ => 2)) =
      A.copy B J v (occupationBasis one_pos J 0 - σ • occupationBasis one_pos J (fun _ => 2))
  rw [map_sub, map_smul]

private def matrixLift (A : PlaneAction H (1 + 0)) (x y : K.E) : Op H :=
  (copySlot B J ht A x).comp (copySlot B J ht A y).adjoint

private theorem matrixLift_error (A : PlaneAction H (1 + 0)) (x y : K.E) (v : H.E) :
    ‖matrixLift B J ht A x x v - matrixLift B J ht A y y v‖ ≤
      (‖x‖ + ‖y‖) * ‖x - y‖ * ‖v‖ := by
  let X := copySlot B J ht A x
  let Y := copySlot B J ht A y
  let D := copySlot B J ht A (x - y)
  have hD : D = X - Y := copySlot_sub B J ht A x y
  have hsplit : X (X.adjoint v) - Y (Y.adjoint v) = D (X.adjoint v) + Y (D.adjoint v) := by
    rw [hD, map_sub, sub_apply,
      sub_apply, map_sub]
    abel_nf
  have hn (T : A.spectator.E →L[ℂ] H.E) : ‖T.adjoint‖ = ‖T‖ :=
    ContinuousLinearMap.adjoint.norm_map T
  have hx : ‖X.adjoint v‖ ≤ ‖x‖ * ‖v‖ := by
    calc
      _ ≤ ‖X.adjoint‖ * ‖v‖ := X.adjoint.le_opNorm _
      _ ≤ _ := by rw [hn]; exact mul_le_mul_of_nonneg_right (copySlot_norm B J ht A x) (norm_nonneg _)
  have hd : ‖D.adjoint v‖ ≤ ‖x - y‖ * ‖v‖ := by
    calc
      _ ≤ ‖D.adjoint‖ * ‖v‖ := D.adjoint.le_opNorm _
      _ ≤ _ := by rw [hn]; exact mul_le_mul_of_nonneg_right (copySlot_norm B J ht A _) (norm_nonneg _)
  change ‖X (X.adjoint v) - Y (Y.adjoint v)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖D (X.adjoint v)‖ + ‖Y (D.adjoint v)‖ := norm_add_le _ _
    _ ≤ ‖D‖ * ‖X.adjoint v‖ + ‖Y‖ * ‖D.adjoint v‖ :=
      add_le_add (D.le_opNorm _) (Y.le_opNorm _)
    _ ≤ ‖x - y‖ * (‖x‖ * ‖v‖) + ‖y‖ * (‖x - y‖ * ‖v‖) :=
      add_le_add (mul_le_mul (copySlot_norm B J ht A _) hx (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (copySlot_norm B J ht A _) hd (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem copySlot_coherent (A : PlaneAction H (1 + 0)) (z : Label) :
    copySlot B J ht A (ket one_pos B J z) = (unitaryOp (A.W (PlaneAction.point B z))).comp
      (A.includeGround.toContinuousLinearMap) := by
  ext v
  change A.copy B J v (ket one_pos B J z) = A.W (PlaneAction.point B z) (A.includeGround v)
  exact A.copy_ket B J ht v z

private theorem conjugateVacuum (A : PlaneAction H (1 + 0)) :
    A.includeGround.toContinuousLinearMap.comp A.includeGround.toContinuousLinearMap.adjoint =
      vacuumProjection A := by
  rw [vacuumProjection_eq]
  ext v
  symm
  refine A.ground.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact (A.includeGround.toContinuousLinearMap.adjoint v).property
  · intro w hw
    rw [inner_eq_zero_symm, inner_sub_right]
    let u : A.spectator.E := ⟨w, hw⟩
    change ⟪A.includeGround u, v⟫_ℂ - ⟪A.includeGround u,
      A.includeGround (A.includeGround.toContinuousLinearMap.adjoint v)⟫_ℂ = 0
    rw [A.includeGround.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
    exact sub_self _

private theorem unitary_adjoint_neg (A : PlaneAction H (1 + 0)) (z : PhaseSpace (1 + 0)) :
    (unitaryOp (A.W z)).adjoint = unitaryOp (A.W (-z)) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact A.undo z u v

private theorem matrixLift_coherent (A : PlaneAction H (1 + 0)) (z w : Label) (v : H.E) :
    matrixLift B J ht A (ket one_pos B J z) (ket one_pos B J w) v =
      A.W (PlaneAction.point B z) (vacuumProjection A (A.W (-PlaneAction.point B w) v)) := by
  simp only [matrixLift, copySlot_coherent, ContinuousLinearMap.adjoint_comp, unitary_adjoint_neg]
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc
    (unitaryOp (A.W (PlaneAction.point B z))), conjugateVacuum]
  rfl

private theorem copySlot_sum {ι : Type*} (A : PlaneAction H (1 + 0)) (I : Finset ι)
    (a : ι → ℂ) (x : ι → K.E) :
    copySlot B J ht A (∑ i ∈ I, a i • x i) = ∑ i ∈ I, a i • copySlot B J ht A (x i) := by
  ext v
  simp only [copySlot_apply, map_sum, map_smul, sum_apply,
    smul_apply]

private theorem matrixLift_sum {ι : Type*} (A : PlaneAction H (1 + 0)) (I : Finset ι)
    (a : ι → ℂ) (z : ι → Label) (v : H.E) :
    let x := ∑ i ∈ I, a i • ket one_pos B J (z i)
    matrixLift B J ht A x x v = ∑ i ∈ I, ∑ j ∈ I,
      (a i * conj (a j)) • A.W (PlaneAction.point B (z i))
        (vacuumProjection A (A.W (-PlaneAction.point B (z j)) v)) := by
  dsimp only
  simp only [matrixLift, copySlot_sum, map_sum, map_smulₛₗ, ContinuousLinearMap.comp_apply,
    sum_apply, smul_apply, RingHom.id_apply]
  simp only [← matrixLift_coherent B J ht A, matrixLift, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

include ht in
/-- The reference approximation error can be made arbitrarily small using
only the installed coherent totality, uniformly in the compared planes. -/
theorem exists_reference_approximation (σ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Label →₀ ℂ,
      ‖(occupationBasis one_pos J 0 - σ • occupationBasis one_pos J (fun _ => 2)) -
        ∑ z ∈ a.support, a z • ket one_pos B J z‖ < δ := by
  obtain ⟨a, ha⟩ := ht.exists_dist_lt (oscillatorDifference J σ) hδ
  change dist (oscillatorDifference J σ) ((Finsupp.linearCombination ℂ (ket one_pos B J)) a) < δ at ha
  exact ⟨a, by simpa only [oscillatorDifference, dist_eq_norm, Finsupp.linearCombination_apply, Finsupp.sum] using ha⟩

/-- A common finite coherent approximation of `|0⟩ - σ |2⟩` compares the exact
occupation swaps on an entering vector. The first term is its explicitly
given reference oscillator error. The second uses translated vacuum matrix
units and the polynomial Weyl estimate on that vector alone. -/
theorem exchange_difference {ι : Type*} (A C : PlaneAction H (1 + 0)) (U V : Unitary H H)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) = exchangeSign σ i • (A.columns B J ht).V (exchange i) v)
    (hV : ∀ i v, V ((C.columns B J ht).V i v) = exchangeSign σ i • (C.columns B J ht).V (exchange i) v)
    (I : Finset ι) (a : ι → ℂ) (z : ι → Label) (v : H.E) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hW : ∀ t, ‖A.W t v - C.W t v‖ ≤ ε * (1 + ‖t‖) ^ m) :
    let d := occupationBasis one_pos J 0 - σ • occupationBasis one_pos J (fun _ => 2)
    let x := ∑ i ∈ I, a i • ket one_pos B J (z i)
    ‖U v - V v‖ ≤ 2 * (‖d‖ + ‖x‖) * ‖d - x‖ * ‖v‖ +
      ∑ i ∈ I, ∑ j ∈ I, ‖a i * conj (a j)‖ *
        (‖(gVolume 1 (1 + 0))⁻¹‖ *
          (ε * (1 + ‖PlaneAction.point B (z i)‖ + ‖PlaneAction.point B (z j)‖) ^ m) *
          (∫ w : PhaseSpace (1 + 0), weightG 1 w * (1 + ‖w‖) ^ m)) := by
  dsimp only
  let d := oscillatorDifference J σ
  let x := ∑ i ∈ I, a i • ket one_pos B J (z i)
  let F := fun (E : PlaneAction H (1 + 0)) => matrixLift B J ht E
  have hAu : U v = v - F A d d v := by
    have h := DFunLike.congr_fun (exchange_eq_columnDifference _ _ hσ hU) v
    rw [columnDifference_eq B J ht A σ] at h
    exact h
  have hCv : V v = v - F C d d v := by
    have h := DFunLike.congr_fun (exchange_eq_columnDifference _ _ hσ hV) v
    rw [columnDifference_eq B J ht C σ] at h
    exact h
  rw [hAu, hCv, sub_sub_sub_cancel_left, norm_sub_rev]
  let b := fun i j => ‖a i * conj (a j)‖ * (‖(gVolume 1 (1 + 0))⁻¹‖ *
    (ε * (1 + ‖PlaneAction.point B (z i)‖ + ‖PlaneAction.point B (z j)‖) ^ m) *
      (∫ w : PhaseSpace (1 + 0), weightG 1 w * (1 + ‖w‖) ^ m))
  have hmid : ‖F A x x v - F C x x v‖ ≤ ∑ i ∈ I, ∑ j ∈ I, b i j := by
    dsimp [F, x]
    rw [matrixLift_sum B J ht A I a z v, matrixLift_sum B J ht C I a z v]
    simp only [← Finset.sum_sub_distrib, ← smul_sub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    dsimp only [b]
    have h := translatedVacuum_difference A C (PlaneAction.point B (z i))
      (-PlaneAction.point B (z j)) v m ε hε hW
    rw [norm_neg] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have h₁ := matrixLift_error B J ht A d x v
  have h₂ := matrixLift_error B J ht C d x v
  have hl := norm_sub_le_norm_sub_add_norm_sub (F A d d v) (F A x x v) (F C d d v)
  have hr := norm_sub_le_norm_sub_add_norm_sub (F A x x v) (F C x x v) (F C d d v)
  rw [norm_sub_rev (F C x x v)] at hr
  refine (hl.trans (add_le_add h₁ (hr.trans (add_le_add hmid h₂)))).trans_eq ?_
  change _ = 2 * (‖d‖ + ‖x‖) * ‖d - x‖ * ‖v‖ + ∑ i ∈ I, ∑ j ∈ I, b i j
  ring

end ColumnSwap

end QG.Scalar.Binding.ReceiptPrecursorSwapComparison
