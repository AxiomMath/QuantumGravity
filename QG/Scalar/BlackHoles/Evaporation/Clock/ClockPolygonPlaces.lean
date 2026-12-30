import QG.Scalar.BlackHoles.Evaporation.Clock.ClockResidentInverse
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Vector-valued packed key coefficients in the canonical polygon view. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Evaporation.ClockPolygonPlaces

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView (Shapes)
open ClockResidentInverse (Address)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {s : IdleLaw.Setting} (p : Packed s)

private theorem eq_ae_of_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ w : E, (fun z => ⟪w, f z⟫_ℂ) =ᵐ[μ] fun z => ⟪w, g z⟫_ℂ) :
    f =ᵐ[μ] g := by
  obtain ⟨t, ht, hm⟩ := (hf.sub hg).isSeparable_ae_range
  have hz := ae_eq_zero_of_forall_dual_of_isSeparable ℂ ht
    (f := fun z => f z - g z) ?_ hm
  · exact hz.mono fun z hz => sub_eq_zero.mp hz
  · intro c
    obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective c
    filter_upwards [h w] with z hz
    simp [InnerProductSpace.toDual_apply_apply, inner_sub_right, hz]

private theorem ae_prod_eq_of_ae_ae {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup G] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f g : X × Y → G} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν)) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = g (x, y)) :
    f =ᵐ[μ.prod ν] g := by
  change ∀ᵐ z ∂μ.prod ν, f z = g z
  rw [ae_iff]
  change (μ.prod ν) {z | f z = g z}ᶜ = 0
  rw [Measure.prod_apply₀ (hf.nullMeasurableSet_eq_fun hg).compl]
  have h0 : (fun x => ν (Prod.mk x ⁻¹' {z | f z = g z}ᶜ)) =ᵐ[μ] 0 :=
    h.mono fun x hx => ae_iff.mp hx
  rw [lintegral_congr_ae h0]
  exact lintegral_zero

/-- Upgrade the weak coefficient law on the three output variables to
the joint vector law before applying the radial inverse. The ambient
Hilbert space may be nonseparable. -/
theorem eq_ae_of_weak_view {K : Type*} [MeasurableSpace K] {ν : Measure K} [SFinite ν]
    {f g : K × ℝ × Shape41 → E}
    (hf : AEStronglyMeasurable f (ν.prod (volume.prod volume)))
    (hg : AEStronglyMeasurable g (ν.prod (volume.prod volume)))
    (h : ∀ w : E, ∀ᵐ k ∂ν, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      ⟪w, f (k, ζ, y)⟫_ℂ = ⟪w, g (k, ζ, y)⟫_ℂ) :
    ∀ᵐ k ∂ν, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume, f (k, ζ, y) = g (k, ζ, y) := by
  have ha : f =ᵐ[ν.prod (volume.prod volume)] g := by
    apply eq_ae_of_inner hf hg
    intro w
    let F := fun z => ⟪w, f z⟫_ℂ
    let G := fun z => ⟪w, g z⟫_ℂ
    have hF : AEStronglyMeasurable F (ν.prod (volume.prod volume)) :=
      ((innerSL ℂ w).continuous).comp_aestronglyMeasurable hf
    have hG : AEStronglyMeasurable G (ν.prod (volume.prod volume)) :=
      ((innerSL ℂ w).continuous).comp_aestronglyMeasurable hg
    apply ae_prod_eq_of_ae_ae hF hG
    filter_upwards [h w, hF.prodMk_left, hG.prodMk_left] with k hk hFk hGk
    exact ae_prod_eq_of_ae_ae hFk hGk hk
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with k hk
  exact Measure.ae_ae_of_ae_prod hk

/-- Take the normalized key coefficient against the original guarded
frequency section, with the spectator vector in the integral. -/
def moment (f : Wave) (u : ℝ → E) : E :=
  ∫ η in Ioi 0, conj (f η) • u η

theorem inner_moment (f : Wave) (u : ℝ → E) (w : E)
    (h : IntegrableOn (fun η => conj (f η) • u η) (Ioi 0)) :
    ⟪w, moment f u⟫_ℂ = waveGram f (fun η => ⟪w, u η⟫_ℂ) := by
  unfold moment waveGram
  have hcomm := (innerSL ℂ w).integral_comp_comm h
  simp only [innerSL_apply_apply, inner_smul_right] at hcomm
  exact hcomm.symm

open QG.Canonical.PartnerEntry (scalarFourier)

/-- The scalar character used by the actual polygon view is unitary
for counting measure on its two sign coordinates. -/
theorem scalarGram (s b d : Bool) :
    (∑ e : Bool, conj (scalarFourier (s, e) b) * scalarFourier (s, e) d) =
      if b = d then 1 else 0 := by
  have hp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hn : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases b <;> cases d <;>
    simp only [scalarFourier, QG.Canonical.PartnerFrame.character, Fintype.sum_bool,
      Bool.and_false, Bool.and_true,
      Bool.true_eq_false, Bool.false_eq, ite_false, ite_true, one_mul, map_div₀, map_one,
      map_neg, Complex.conj_ofReal] <;> field_simp [hn] <;>
      ring_nf <;> exact hs.symm

omit [CompleteSpace E] in
/-- Invert the scalar sign on arbitrary vector sections. -/
theorem scalar_unmix (s b : Bool) (v : Bool → E) :
    (∑ e : Bool, conj (scalarFourier (s, e) b) •
      (∑ d : Bool, scalarFourier (s, e) d • v d)) = v b := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, scalarGram]
  rw [Finset.sum_eq_single b]
  · simp
  · intro d _ hd
    simp [hd.symm]
  · simp

/-- Coherent coefficients in the spatial shape addresses for the
finite projection on the original keys. -/
def liveCoefficient (a : Fin p.n → E) (j : Address p) : E :=
  ∑ l, waveGram (p.v j.1 j.2) (p.key l) • a l

/-- Evaluate the vector-valued finite key projection at a frequency. -/
def keySection (a : Fin p.n → E) (η : ℝ) : E :=
  ∑ l, p.key l η • a l

private theorem waveGram_project (f g : Wave)
    (h : ∀ i, IntegrableOn (fun η => conj (f η) * p.key i η) (Ioi 0)) :
    waveGram f (∑ i, waveGram (p.key i) g • p.key i) =
      ∑ i, waveGram (p.key i) g * waveGram f (p.key i) := by
  unfold waveGram
  have hp (η : ℝ) : conj (f η) *
      (∑ i, (∫ r in Ioi 0, conj (p.key i r) * g r) • p.key i) η =
      ∑ i, (∫ r in Ioi 0, conj (p.key i r) * g r) * (conj (f η) * p.key i η) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ => (h i).const_mul _)]
  simp only [integral_const_mul]

omit [CompleteSpace E] in
/-- The packed bin basis reconstructs precisely the key section in each
canonical bin. No independence of its spectator coefficients is used. -/
theorem live_synthesis (a : Fin p.n → E) (j : Fin p.bins) :
    ∀ᵐ η ∂volume,
      (∑ l, p.v j l η • liveCoefficient p a ⟨j, l⟩) =
        (p.I j).indicator (keySection p a) η := by
  filter_upwards [eventually_all.mpr (fun l => (p.columns j).2.2 l)] with η hη
  unfold liveCoefficient keySection
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  by_cases h : η ∈ p.I j
  · rw [indicator_of_mem h]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul]
    specialize hη i
    rw [indicator_of_mem h] at hη
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hη
    exact congrArg (· • a i) (by simpa only [mul_comm] using hη.symm)
  · rw [indicator_of_notMem h]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_smul]
    specialize hη i
    rw [indicator_of_notMem h] at hη
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hη
    rw [show (∑ x, p.v j x η * waveGram (p.v j x) (p.key i)) = 0 by
      simpa only [mul_comm] using hη.symm, zero_smul]

section Resident

open QG.Canonical.BH.IdleLaw (Table Placement Chart Link Live radialInverse)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {P : Body.Calibration b} {Y : Body.Assignment f P}
  {T : Table B} {D : Placement Y T} {L : Chart D}
  (N : Link D L) (key : Live B)

/-- The full signed resident forward section on the original chart. -/
def liveView (a : Fin 2)
    (v : Space3 → QG.Canonical.PartnerFrame.Signs → Fin (T.atKey key).packed.n → x.H.E)
    (q : Space3 × ℝ × Shape41) : x.H.E :=
  ∑ e : QG.Canonical.PartnerFrame.Signs, ∑ j : ClockResidentInverse.Address (T.atKey key).packed,
    ClockResidentInverse.profile (T.atKey key).packed (T.atKey key).polygonShapes a e j q.2.1 q.2.2 •
      liveCoefficient (T.atKey key).packed (v q.1 e) j

/-- Apply the original radial inverse to the weak physical view equation.
Its value is the signed projection onto the original keys restricted to
the original bins, with both coordinate measures left in place. -/
theorem resident_of_weak_view (a : Fin 2) (m n : ℕ) (g : Mat3)
    (e : QG.Canonical.PartnerFrame.Signs) (v : x.H.E)
    (coeff : Space3 → QG.Canonical.PartnerFrame.Signs → Fin (T.atKey key).packed.n → x.H.E)
    (hActual : AEStronglyMeasurable (fun (q : Space3 × ℝ × Shape41) =>
      (N.image key).view (.resident a m n) v (g, q.1, q.2.1, q.2.2))
      ((volume : Measure Space3).prod (volume.prod volume)))
    (hIdeal : AEStronglyMeasurable (liveView key a coeff)
      ((volume : Measure Space3).prod (volume.prod volume)))
    (hread : ∀ z : x.H.E, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      ⟪z, (N.image key).view (.resident a m n) v (g, k, ζ, y)⟫_ℂ =
      ⟪z, liveView key a coeff (k, ζ, y)⟫_ℂ) :
    ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
      radialInverse N key (.resident a m n) g e k η v =
        ∑ j, ((T.atKey key).packed.I j).indicator (keySection (T.atKey key).packed (coeff k e)) η := by
  filter_upwards [eq_ae_of_weak_view hActual hIdeal hread] with k hk
  filter_upwards [eventually_all.mpr (live_synthesis (T.atKey key).packed (coeff k e))] with η hη
  rw [ClockResidentInverse.radialInverse_eq N key a m n g e k η v
    (fun d j => liveCoefficient (T.atKey key).packed (coeff k d) j) hk]
  exact Finset.sum_congr rfl fun j _ => hη j

open QG.Canonical.BH.IdleLaw (Feed RecoilSpace places polygonMeasure)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem memLp_slice {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {u : X × Y → E} (hu : MemLp u 2 (volume : Measure (X × Y))) :
    ∀ᵐ x ∂volume, MemLp (fun y => u (x, y)) 2 (volume : Measure Y) := by
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  filter_upwards [hi.prod_right_ae, hu.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hx

omit [CompleteSpace E] in
private theorem integrable_pair {g : Wave} {u : ℝ → E}
    (hg : MemLp g 2 volume) (hu : MemLp u 2 volume) :
    IntegrableOn (fun η => conj (g η) • u η) (Ioi 0) := by
  have hc : MemLp (fun η => conj (g η)) 2 volume :=
    hg.congr_norm (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (RCLike.norm_conj _).symm)
  have hi : MemLp (fun η => conj (g η) • u η) 1 volume := hc.smul hu
  exact ((memLp_one_iff_integrable.mp hi).integrableOn)

/-- The momentum guard is applied before the vector-valued key integral. -/
def guardedRecoil (G : Feed P (T.atKey key)) (u : RecoilSpace x.H) (k : Space3) (η : ℝ) : x.H.E :=
  if ‖k‖ ≤ QG.ScalarModel.BH.r key.val.1 ^ (3/4 : ℝ) then G.recoil.fourier u (η,k) else 0

private theorem guardedRecoil_measurable (G : Feed P (T.atKey key)) (u : RecoilSpace x.H) :
    AEStronglyMeasurable (fun q : Space3 × ℝ => guardedRecoil key G u q.1 q.2) volume := by
  let S : Set (Space3 × ℝ) := {q | ‖q.1‖ ≤ QG.ScalarModel.BH.r key.val.1 ^ (3/4 : ℝ)}
  have hS : MeasurableSet S := isClosed_le (continuous_norm.comp continuous_fst) continuous_const |>.measurableSet
  exact ((Lp.aestronglyMeasurable (G.recoil.fourier u)).comp_quasiMeasurePreserving
    Measure.measurePreserving_swap.quasiMeasurePreserving).indicator hS

private theorem guardedRecoil_memLp (G : Feed P (T.atKey key)) (u : RecoilSpace x.H) :
    ∀ᵐ k ∂volume, MemLp (guardedRecoil key G u k) 2 volume := by
  have hu : MemLp (fun q : Space3 × ℝ => G.recoil.fourier u (q.2, q.1)) 2 volume :=
    (Lp.memLp (G.recoil.fourier u)).comp_measurePreserving Measure.measurePreserving_swap
  filter_upwards [memLp_slice hu] with k hk
  by_cases h : ‖k‖ ≤ QG.ScalarModel.BH.r key.val.1 ^ (3/4 : ℝ)
  · have he : guardedRecoil key G u k = fun η => G.recoil.fourier u (η, k) := by
      funext η
      exact ite_eq_left h
    rw [he]
    exact hk
  · have he : guardedRecoil key G u k = 0 := by
      funext η
      exact ite_eq_right h
    rw [he]
    exact MemLp.zero

private theorem moment_guard_measurable (G : Feed P (T.atKey key)) (u : RecoilSpace x.H)
    {w : Wave} (hw : MemLp w 2 volume) :
    AEStronglyMeasurable (fun k => moment w (guardedRecoil key G u k)) volume := by
  have h : AEStronglyMeasurable (fun q : Space3 × ℝ =>
      conj (w q.2) • guardedRecoil key G u q.1 q.2)
      ((volume : Measure Space3).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
    have hu : AEStronglyMeasurable (fun q : Space3 × ℝ => guardedRecoil key G u q.1 q.2)
        ((volume : Measure Space3).prod ((volume : Measure ℝ).restrict (Ioi 0))) :=
      (guardedRecoil_measurable key G u).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    exact ((continuous_star.comp_aestronglyMeasurable hw.aestronglyMeasurable).restrict.comp_snd).smul hu
  exact h.integral_prod_right'

/-- Joint vector coefficients of the signed, momentum-guarded key projection. -/
def signedCoefficients (G : Feed P (T.atKey key))
    (u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H) (k : Space3)
    (e : QG.Canonical.PartnerFrame.Signs) (i : Fin (T.atKey key).packed.n) : x.H.E :=
  ∑ b : Bool, scalarFourier e b • moment ((T.atKey key).packed.key i)
    (guardedRecoil key G (u (e.1,b)) k)

private theorem liveView_measurable (a : Fin 2)
    (v : Space3 → QG.Canonical.PartnerFrame.Signs → Fin (T.atKey key).packed.n → x.H.E)
    (hv : ∀ e i, AEStronglyMeasurable (fun k => v k e i) volume) :
    AEStronglyMeasurable (liveView key a v) ((volume : Measure Space3).prod (volume.prod volume)) := by
  unfold liveView
  apply Finset.aestronglyMeasurable_fun_sum
  intro e _
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  have hpulse := ((T.atKey key).packed.middle j.1).1.1.1 0 |>.continuous
  have hshape := ((T.atKey key).polygonShapes.liveLaw a e j.1 j.2).1 0 |>.continuous
  have hprof : Continuous (fun q : Space3 × ℝ × Shape41 =>
      ClockResidentInverse.profile (T.atKey key).packed (T.atKey key).polygonShapes a e j q.2.1 q.2.2) :=
    (hpulse.comp continuous_snd.fst).mul (hshape.comp continuous_snd.snd)
  apply hprof.aestronglyMeasurable.smul
  unfold liveCoefficient
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact ((hv e i).const_smul _).comp_fst

private theorem waveGram_mul_integrable {f g : Wave}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    IntegrableOn (fun η => conj (f η) * g η) (Ioi 0) := by
  simpa only [smul_eq_mul] using integrable_pair hf hg

private theorem signedCoefficients_inner (G : Feed P (T.atKey key))
    (u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H) (k : Space3) (w : x.H.E)
    (e : QG.Canonical.PartnerFrame.Signs) (i : Fin (T.atKey key).packed.n)
    (hkey : MemLp ((T.atKey key).packed.key i) 2 volume)
    (hu : ∀ b, MemLp (guardedRecoil key G (u (e.1,b)) k) 2 volume) :
    ⟪w, signedCoefficients key G u k e i⟫_ℂ =
      ∑ b : Bool, scalarFourier e b *
        waveGram ((T.atKey key).packed.key i) (QG.Canonical.BH.IdleLaw.waveCoefficient G w (u (e.1,b)) k) := by
  simp only [signedCoefficients, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun b _ => congrArg (scalarFourier e b * ·) ?_
  rw [inner_moment _ _ _ (integrable_pair hkey (hu b))]
  congr 1
  funext η
  by_cases h : ‖k‖ ≤ QG.ScalarModel.BH.r key.val.1 ^ (3/4 : ℝ) <;>
    simp [guardedRecoil, QG.Canonical.BH.IdleLaw.waveCoefficient, h]

private theorem packed_column_inner (a : Fin 2) (m n : ℕ) (G : Feed P (T.atKey key))
    (u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H)
    (w : x.H.E) (k : Space3) (ζ : ℝ) (y : Shape41)
    (hkey : ∀ i, MemLp ((T.atKey key).packed.key i) 2 volume)
    (hu : ∀ e, MemLp (guardedRecoil key G (u e) k) 2 volume) :
    ⟪w, liveView key a (signedCoefficients key G u) (k, ζ, y)⟫_ℂ =
      ∑ e : QG.Canonical.PartnerFrame.Signs, ∑ b : Bool, scalarFourier e b *
        QG.Canonical.BH.IdleLaw.clockRadial (T.atKey key) (.resident a m n) e (QG.Canonical.BH.IdleLaw.waveCoefficient G w (u (e.1,b)) k) ζ y := by
  have hL1 (j) (l) (i) := waveGram_mul_integrable
    (((T.atKey key).packed.columns j).2.1 l).1 (hkey i)
  simp only [liveView, inner_sum, inner_smul_right, QG.Canonical.BH.IdleLaw.clockRadial, Shapes.liveWave,
    Fintype.sum_sigma, ClockResidentInverse.profile, liveCoefficient]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hSigned (i) := signedCoefficients_inner key G u k w e i (hkey i) (fun b => hu (e.1,b))
  have hProject (j) (l) (b : Bool) := waveGram_project (T.atKey key).packed
    ((T.atKey key).packed.v j l) (QG.Canonical.BH.IdleLaw.waveCoefficient G w (u (e.1,b)) k) (hL1 j l)
  simp_rw [hSigned, hProject]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- On each resident slot, the literal placement equation recovers the
full guarded finite-key projection before the spatial inverse or any cuts. -/
theorem resident_of_places (a : Fin 2) (m n : ℕ) (v out : x.H.E)
    (hkey : ∀ i, MemLp ((T.atKey key).packed.key i) 2 volume)
    (hplace : places (N.source key) (N.image key) v out) :
    ∀ᵐ g ∂(T.atKey key).frame.μ,
      ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
        (∀ e, ⇑(u e) =ᵐ[volume] QG.Canonical.BH.IdleLaw.fieldContinued
          (N.source key) v g e (.resident a m n)) ∧
        ∀ e : QG.Canonical.PartnerFrame.Signs, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
          radialInverse N key (.resident a m n) g e k η out =
            ∑ j, ((T.atKey key).packed.I j).indicator
              (keySection (T.atKey key).packed (signedCoefficients key (N.source key) u k e)) η := by
  let G := N.source key
  let Z := (N.image key).view (.resident a m n) out
  have hZ : ∀ᵐ g ∂(T.atKey key).frame.μ,
      AEStronglyMeasurable (fun q : Space3 × ℝ × Shape41 => Z (g,q.1,q.2.1,q.2.2))
        ((volume : Measure Space3).prod (volume.prod volume)) :=
    (Lp.aestronglyMeasurable Z).prodMk_left
  filter_upwards [hplace.2 (.resident a m n), hZ] with g hg hZg
  obtain ⟨u, hrep, hweak⟩ := hg
  refine ⟨u, hrep, fun e => resident_of_weak_view N key a m n g e out
    (signedCoefficients key G u) hZg ?_ ?_⟩
  · apply liveView_measurable
    intro d i
    unfold signedCoefficients
    apply Finset.aestronglyMeasurable_fun_sum
    intro b _
    exact (moment_guard_measurable key G (u (d.1,b)) (hkey i)).const_smul _
  · intro w
    have hU : ∀ᵐ k ∂volume, ∀ d : QG.Canonical.PartnerFrame.Signs,
        MemLp (guardedRecoil key G (u d) k) 2 volume :=
      eventually_all.mpr fun d => guardedRecoil_memLp key G (u d)
    filter_upwards [hweak w, hU] with k hk hku
    filter_upwards [hk] with ζ hζ
    filter_upwards [hζ] with y hy
    exact hy.trans (packed_column_inner key a m n G u w k ζ y hkey hku).symm


/-- The departed output retains the same finite key section, with a known
phase and a sign-tagged normalized spent shape. -/
def spentView (a : Fin 3) (date : Option ℕ)
    (v : Space3 → QG.Canonical.PartnerFrame.Signs → Fin (T.atKey key).packed.n → x.H.E)
    (q : Space3 × ℝ × Shape41) : x.H.E :=
  ∑ e : QG.Canonical.PartnerFrame.Signs,
    (clockLeave (T.atKey key).d date q.2.1 * (T.atKey key).polygonShapes.spent a e date q.2.2) •
      keySection (T.atKey key).packed (v q.1 e) q.2.1

private theorem spentView_measurable (a : Fin 3) (date : Option ℕ)
    (v : Space3 → QG.Canonical.PartnerFrame.Signs → Fin (T.atKey key).packed.n → x.H.E)
    (hv : ∀ e i, AEStronglyMeasurable (fun k => v k e i) volume)
    (hkey : ∀ i, MemLp ((T.atKey key).packed.key i) 2 volume) :
    AEStronglyMeasurable (spentView key a date v) ((volume : Measure Space3).prod (volume.prod volume)) := by
  unfold spentView
  apply Finset.aestronglyMeasurable_fun_sum
  intro e _
  have hleave : Continuous (clockLeave (T.atKey key).d date) := by
    unfold clockLeave
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hshape := ((T.atKey key).polygonShapes.spentLaw a e date).1 0 |>.continuous
  have hprof : Continuous (fun q : Space3 × ℝ × Shape41 =>
      clockLeave (T.atKey key).d date q.2.1 * (T.atKey key).polygonShapes.spent a e date q.2.2) :=
    (hleave.comp continuous_snd.fst).mul (hshape.comp continuous_snd.snd)
  apply hprof.aestronglyMeasurable.smul
  unfold keySection
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact (hkey i).aestronglyMeasurable.comp_fst.comp_snd.smul (hv e i).comp_fst

private theorem spent_column_inner (a : Fin 3) (date : Option ℕ) (G : Feed P (T.atKey key))
    (u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H)
    (w : x.H.E) (k : Space3) (η : ℝ) (y : Shape41)
    (hkey : ∀ i, MemLp ((T.atKey key).packed.key i) 2 volume)
    (hu : ∀ e, MemLp (guardedRecoil key G (u e) k) 2 volume) :
    ⟪w, spentView key a date (signedCoefficients key G u) (k, η, y)⟫_ℂ =
      ∑ e : QG.Canonical.PartnerFrame.Signs, ∑ b : Bool, scalarFourier e b *
        QG.Canonical.BH.IdleLaw.clockRadial (T.atKey key) (.departed a date) e
          (QG.Canonical.BH.IdleLaw.waveCoefficient G w (u (e.1,b)) k) η y := by
  simp only [spentView, inner_sum, inner_smul_right, QG.Canonical.BH.IdleLaw.clockRadial,
    keySection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hSigned (i) := signedCoefficients_inner key G u k w e i (hkey i) (fun b => hu (e.1,b))
  simp only [hSigned, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-- The installed departed inverse cancels its physical phase and removes
the distinct sign profiles before estimating the column. -/
theorem spent_radialInverse_eq (a : Fin 3) (date : Option ℕ) (g : Mat3)
    (e : QG.Canonical.PartnerFrame.Signs) (k : Space3) (η : ℝ) (out : x.H.E)
    (u : Space3 → QG.Canonical.PartnerFrame.Signs → Fin (T.atKey key).packed.n → x.H.E)
    (hread : ∀ᵐ y ∂volume,
      (N.image key).view (.departed a date) out (g, k, η, y) = spentView key a date u (k, η, y)) :
    radialInverse N key (.departed a date) g e k η out =
      keySection (T.atKey key).packed (u k e) η := by
  let M := (T.atKey key).polygonShapes
  let f (d : QG.Canonical.PartnerFrame.Signs) (y : Shape41) :=
    clockLeave (T.atKey key).d date η * M.spent a d date y
  let z := keySection (T.atKey key).packed (u k e) η
  have hzero (d : QG.Canonical.PartnerFrame.Signs) (hd : d ≠ e) (y : Shape41) :
      conj (f e y) * f d y = 0 := by
    by_cases hz : M.spent a e date y = 0
    · simp [f, hz]
    have hz' : M.spent a d date y = 0 := by
      by_contra hn
      exact hd (((M.spentLaw a d date).2.2.2 y (subset_tsupport _ hn)).2.1.symm.trans
        ((M.spentLaw a e date).2.2.2 y (subset_tsupport _ hz)).2.1)
    simp [f, hz']
  have hnorm : ‖clockLeave (T.atKey key).d date η‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  calc
    _ = ∫ y, ((‖M.spent a e date y‖ ^ 2 : ℝ) : ℂ) • z := by
      unfold radialInverse
      dsimp only
      apply integral_congr_ae
      filter_upwards [hread] with y hy
      rw [hy]
      change conj (f e y) • (∑ d, f d y • keySection (T.atKey key).packed (u k d) η) = _
      rw [Finset.smul_sum, Finset.sum_eq_single e]
      · rw [smul_smul, Complex.conj_mul']
        simp only [f, z, norm_mul, hnorm, one_mul, Complex.ofReal_pow]
      · intro d _ hd
        rw [smul_smul, hzero d hd, zero_smul]
      · simp
    _ = z := by
      rw [integral_smul_const, integral_complex_ofReal, (M.spentLaw a e date).2.1]
      simp

/-- On each departed slot the same literal placement equation supplies
both coefficient identification and removal of the fixed clock phase. -/
theorem spent_of_places (a : Fin 3) (date : Option ℕ) (v out : x.H.E)
    (hkey : ∀ i, MemLp ((T.atKey key).packed.key i) 2 volume)
    (hplace : places (N.source key) (N.image key) v out) :
    ∀ᵐ g ∂(T.atKey key).frame.μ,
      ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
        (∀ e, ⇑(u e) =ᵐ[volume] QG.Canonical.BH.IdleLaw.fieldContinued
          (N.source key) v g e (.departed a date)) ∧
        ∀ e : QG.Canonical.PartnerFrame.Signs, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
          radialInverse N key (.departed a date) g e k η out =
            keySection (T.atKey key).packed (signedCoefficients key (N.source key) u k e) η := by
  let G := N.source key
  let Z := (N.image key).view (.departed a date) out
  have hZ : ∀ᵐ g ∂(T.atKey key).frame.μ,
      AEStronglyMeasurable (fun q : Space3 × ℝ × Shape41 => Z (g,q.1,q.2.1,q.2.2))
        ((volume : Measure Space3).prod (volume.prod volume)) :=
    (Lp.aestronglyMeasurable Z).prodMk_left
  filter_upwards [hplace.2 (.departed a date), hZ] with g hg hZg
  obtain ⟨u, hrep, hweak⟩ := hg
  have hIdeal : AEStronglyMeasurable (spentView key a date (signedCoefficients key G u))
      ((volume : Measure Space3).prod (volume.prod volume)) := by
    apply spentView_measurable _ _ _ _ _ hkey
    intro d i
    unfold signedCoefficients
    apply Finset.aestronglyMeasurable_fun_sum
    intro b _
    exact (moment_guard_measurable key G (u (d.1,b)) (hkey i)).const_smul _
  have hV := eq_ae_of_weak_view hZg hIdeal (fun w => by
    have hU : ∀ᵐ k ∂volume, ∀ d : QG.Canonical.PartnerFrame.Signs,
        MemLp (guardedRecoil key G (u d) k) 2 volume :=
      eventually_all.mpr fun d => guardedRecoil_memLp key G (u d)
    filter_upwards [hweak w, hU] with k hk hku
    filter_upwards [hk] with η hη
    filter_upwards [hη] with y hy
    exact hy.trans (spent_column_inner key a date G u w k η y hkey hku).symm)
  refine ⟨u, hrep, fun e => ?_⟩
  filter_upwards [hV] with k hk
  filter_upwards [hk] with η hη
  exact spent_radialInverse_eq N key a date g e k η out (signedCoefficients key G u) hη

/-- Decode the two scalar characters on a common signed key section. -/
theorem keySection_signed_unmix (G : Feed P (T.atKey key))
    (u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H) (k : Space3) (η : ℝ)
    (s b : Bool) :
    (∑ e : Bool, conj (scalarFourier (s,e) b) •
      keySection (T.atKey key).packed (signedCoefficients key G u k (s,e)) η) =
    keySection (T.atKey key).packed (fun i =>
      moment ((T.atKey key).packed.key i) (guardedRecoil key G (u (s,b)) k)) η := by
  unfold keySection
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm (conj (scalarFourier (s, _) b)), ← smul_smul, ← Finset.smul_sum]
  rw [show (∑ e : Bool, conj (scalarFourier (s,e) b) • signedCoefficients key G u k (s,e) i) =
      moment ((T.atKey key).packed.key i) (guardedRecoil key G (u (s,b)) k) from
    scalar_unmix s b (fun d => moment ((T.atKey key).packed.key i) (guardedRecoil key G (u (s,d)) k))]

end Resident

end QG.Scalar.Evaporation.ClockPolygonPlaces
