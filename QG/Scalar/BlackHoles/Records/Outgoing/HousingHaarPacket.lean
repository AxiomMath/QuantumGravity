import QG.Scalar.BlackHoles.Records.Outgoing.HousingHaarAverage
import QG.Scalar.BlackHoles.Records.Outgoing.HousingRetunedWindows

/-! The normalized Haar average of a concrete unshifted residual-ball packet. -/

noncomputable section

set_option maxHeartbeats 450000

open Filter MeasureTheory Set
open scoped Classical BigOperators InnerProductSpace ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Scalar.Binding
open ScalarModel.BH.Driven (bandwidth)
open BindingInternalRotation (spatial spatial_rotationMatrix)
open BindingSourceRotation (spinMix spinWeight spinEntry wave_boost_rest)
open private spatial_inv spatial_continuous from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private RowRotation.sectionWave_pull RowRotation.spinWeight_scalar_iff
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private localCoefficient packet packetTerm packetTerm_measurable packetTerm_bounds
  packet_memLp packet_perm packet_not_ae_zero section_eq_packet
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private packet_above from QG.Scalar.BlackHoles.Records.Outgoing.HousingBodyBands
open private housingSectors housingFrequencyBand_measurable
  from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private sectionWave_smul from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity

namespace HousingHaar

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {n : ℕ} {a R : ℝ} {U : Set ℝ} {K : Shell n} {ε : ℝ}

def coefficient (K : Shell n) (ε : ℝ) (q : Space3) (k : Shell n) (σ : Spins n) : ℂ :=
  ∫ g, localCoefficient K ε (spatial g⁻¹ q) (shell g⁻¹ k) σ ∂vacancySO3Haar

theorem coefficient_support {q : Space3} {k : Shell n} {σ : Spins n}
    (h : coefficient K ε q k σ ≠ 0) :
    ∃ g : VacancySO3, (spatial g⁻¹ q, shell g⁻¹ k) ∈ Metric.ball (0, K) ε ∧
      ∀ i, σ i = sc := by
  by_contra hn
  apply h
  unfold coefficient
  refine (integral_congr_ae (g := fun _ => 0) (ae_of_all _ fun g => ?_)).trans (integral_zero VacancySO3 ℂ)
  exact ite_eq_right (fun hg => hn ⟨g, hg⟩)

private theorem coefficient_integrable (K : Shell n) (ε : ℝ) (q : Space3) (k : Shell n) (σ : Spins n) :
    Integrable (fun g : VacancySO3 => localCoefficient K ε (spatial g⁻¹ q) (shell g⁻¹ k) σ)
      vacancySO3Haar := by
  have hq : Continuous (fun g : VacancySO3 => spatial g⁻¹ q) := by
    have hh : Continuous (fun g : VacancySO3 => (g⁻¹, q)) :=
      continuous_inv.prodMk continuous_const
    have hi := spatial_continuous.comp hh
    simpa only [Function.comp_def] using hi
  have hk : Continuous (fun g : VacancySO3 => shell g⁻¹ k) := by
    have hh : Continuous (fun g : VacancySO3 => (g, k)) :=
      continuous_id.prodMk continuous_const
    have hi := (pull_continuous n).comp hh
    simpa only [Function.comp_def] using hi
  by_cases hσ : ∀ i, σ i = sc
  · have hball : MeasurableSet {g : VacancySO3 | (spatial g⁻¹ q, shell g⁻¹ k) ∈ Metric.ball (0, K) ε} :=
      (hq.prodMk hk).measurable (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball ((0 : Space3), K) ε))
    have hmeas : Measurable (fun g : VacancySO3 => localCoefficient K ε (spatial g⁻¹ q) (shell g⁻¹ k) σ) := by
      have he (g : VacancySO3) :
          localCoefficient K ε (spatial g⁻¹ q) (shell g⁻¹ k) σ =
            if (spatial g⁻¹ q, shell g⁻¹ k) ∈ Metric.ball (0, K) ε then 1 else 0 := by
        by_cases h : (spatial g⁻¹ q, shell g⁻¹ k) ∈ Metric.ball (0, K) ε
        · rw [localCoefficient, ite_eq_left ⟨h, hσ⟩, ite_eq_left h]
        · rw [localCoefficient, ite_eq_right (fun hp => h hp.1), ite_eq_right h]
      simp_rw [he]
      exact (measurable_const (a := (1 : ℂ))).ite hball (measurable_const (a := (0 : ℂ)))
    exact (integrable_const (μ := vacancySO3Haar) (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun g => by simp only [localCoefficient]; split <;> simp)
  · have he : (fun g : VacancySO3 => localCoefficient K ε (spatial g⁻¹ q) (shell g⁻¹ k) σ) =
        fun _ => 0 := by
      funext g
      exact ite_eq_right (fun h => hσ h.2)
    rw [he]
    exact integrable_const 0

private def realPacket (c : Constants) (a : ℝ) (K : Shell n) (ε : ℝ) (w : Shell (n + 3)) : ℝ :=
  (packet c a false K ε w).re

private theorem realPacket_measurable (c : Constants) (a : ℝ) (K : Shell n) (ε : ℝ) :
    Measurable (realPacket c a K ε) := by
  change Measurable (fun w => (packet c a false K ε w).re)
  simp only [packet, Complex.ofReal_re]
  exact Finset.measurable_sum _ fun τ _ => (packetTerm_measurable c a false K ε).comp
    (continuous_pi fun i => continuous_apply (τ i)).measurable

private theorem realPacket_bounds (c : Constants) (a : ℝ) (K : Shell n) (ε : ℝ) (w : Shell (n + 3)) :
    realPacket c a K ε w ∈ Icc 0 (Fintype.card (Equiv.Perm (Fin (n + 3))) : ℝ) := by
  simp only [realPacket, packet, Complex.ofReal_re]
  refine ⟨Finset.sum_nonneg fun τ _ => (packetTerm_bounds c a false K ε (w ∘ τ)).1, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (fun τ _ => (packetTerm_bounds c a false K ε (w ∘ τ)).2) :
      ∑ τ : Equiv.Perm (Fin (n + 3)), packetTerm c a false K ε (w ∘ τ) ≤ ∑ _τ, (1 : ℝ))

private theorem realPacket_cast (c : Constants) (a : ℝ) (K : Shell n) (ε : ℝ) (w : Shell (n + 3)) :
    (realPacket c a K ε w : ℂ) = packet c a false K ε w := by
  simp only [realPacket, packet, Complex.ofReal_re]

private def averagedPacket (c : Constants) (a : ℝ) (K : Shell n) (ε : ℝ) (w : Shell (n + 3)) : ℂ :=
  (average (realPacket c a K ε) w : ℂ)

private theorem averagedPacket_perm (c : Constants) (a : ℝ) (K : Shell n) (ε : ℝ)
    (τ : Equiv.Perm (Fin (n + 3))) (w : Shell (n + 3)) :
    averagedPacket c a K ε (w ∘ τ) = averagedPacket c a K ε w := by
  unfold averagedPacket average
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change (packet c a false K ε (shell g⁻¹ (w ∘ τ))).re = _
    rw [show shell g⁻¹ (w ∘ τ) = shell g⁻¹ w ∘ τ from rfl, packet_perm]
    rfl

private theorem averagedPacket_not_ae_zero (c : Constants) {a : ℝ} (ha : 0 < a)
    (K : Shell n) {ε : ℝ} (hε : 0 < ε) :
    ¬ averagedPacket c a K ε =ᵐ[volume] 0 := by
  intro hz
  let f := realPacket c a K ε
  have hf := realPacket_measurable c a K ε
  have hb := realPacket_bounds c a K ε
  have hmass := average_mass hf (fun k => (hb k).1) (fun k => (hb k).2)
  have havg : (fun k => ENNReal.ofReal (average f k)) =ᵐ[volume] 0 := by
    filter_upwards [hz] with k hk
    change (average f k : ℂ) = 0 at hk
    have hr : average f k = 0 := by simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hk
    simp only [Pi.zero_apply, hr, ENNReal.ofReal_zero]
  have hzMass : (∫⁻ k, ENNReal.ofReal (f k) ∂(volume : Measure (Shell (n + 3)))) = 0 := by
    rw [← hmass, lintegral_congr_ae havg]
    exact lintegral_zero
  have hzero := (lintegral_eq_zero_iff hf.ennreal_ofReal).mp hzMass
  apply packet_not_ae_zero c ha false K hε
  filter_upwards [hzero] with k hk
  have hf0 : f k = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (by simpa using hk)) (hb k).1
  change packet c a false K ε k = 0
  rw [← realPacket_cast, show realPacket c a K ε k = 0 from hf0, Complex.ofReal_zero]

private theorem section_integral (x : Realized c) (p : Body.Calibration b)
    (K : Shell n) (ε a : ℝ) (U : Set ℝ) (w : Shell (n + 3)) (σ : Spins (n + 3)) :
    Body.sectionWave p x a false true U (coefficient K ε) w σ =
      ∫ g : VacancySO3, Body.sectionWave p x a false true U (localCoefficient K ε) (shell g⁻¹ w) σ
        ∂vacancySO3Haar := by
  let g₀ := localCoefficient K ε
  have hpull (g : VacancySO3) :
      Body.sectionWave p x a false true U g₀ (shell g⁻¹ w) =
        Body.sectionWave p x a false true U (fun q k => g₀ (spatial g⁻¹ q) (shell g⁻¹ k)) w := by
    simpa only [spatial_inv, shell] using
      (RowRotation.sectionWave_pull p x (spatial g) a false true U g₀ w)
  change _ = ∫ g : VacancySO3, Body.sectionWave p x a false true U g₀ (shell g⁻¹ w) σ ∂vacancySO3Haar
  simp_rw [hpull]
  let term (τ : Equiv.Perm (Fin (n + 3))) (g : VacancySO3) : ℂ :=
    let y := fun i : Fin 3 => τ (Fin.natAdd n i)
    let z := fun i : Fin n => τ (Fin.castAdd 3 i)
    let q := c.length • ∑ i, w (y i)
    if (∀ i, σ (y i) = sc) ∧ Body.row p c a false true q (w ∘ z) (σ ∘ z) ∧
        Body.price p c a true (w ∘ z) ∈ U then
      (∏ i, Body.marker a false (frequency c (w (y i)))) *
        g₀ (spatial g⁻¹ q) (shell g⁻¹ (w ∘ z)) (σ ∘ z)
    else 0
  change _ = ∫ g, ∑ τ, term τ g ∂vacancySO3Haar
  have hint (τ : Equiv.Perm (Fin (n + 3))) : Integrable (term τ) vacancySO3Haar := by
    dsimp only [term]
    split
    · exact (coefficient_integrable K ε _ _ _).const_mul _
    · exact integrable_const 0
  rw [integral_finsetSum _ fun τ _ => hint τ]
  unfold Body.sectionWave
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only [term]
  split
  · rw [coefficient, integral_const_mul]
  · rw [integral_zero]

theorem sectionWave_average
    (hrow : ∀ t ∈ Metric.ball (0, K) ε,
      Body.row p c a false true t.1 t.2 (vacancyScalarSpin n) ∧ Body.price p c a true t.2 ∈ U) :
    Body.sectionWave p x a false true U (coefficient K ε) =
      vacancyScalarSector (averagedPacket c a K ε) := by
  funext w σ
  rw [section_integral]
  simp_rw [section_eq_packet p c hrow, vacancyScalarSector]
  by_cases hs : σ = vacancyScalarSpin (n + 3)
  · simp only [hs, ite_true, averagedPacket, average]
    refine (integral_congr_ae (g := fun g => (realPacket c a K ε (shell g⁻¹ w) : ℂ))
      (ae_of_all _ fun g => (realPacket_cast c a K ε (shell g⁻¹ w)).symm)).trans ?_
    exact integral_ofReal
  · simp only [hs, ite_false, integral_zero]

private theorem spinMix_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) {N : ℕ} (f : Shell N → ℂ)
    (w : Shell N) (σ : Spins N) :
    spinMix R (vacancyScalarSector f w) σ = vacancyScalarSector f w σ := by
  unfold spinMix
  rw [Finset.sum_eq_single (vacancyScalarSpin N)]
  · by_cases hs : σ = vacancyScalarSpin N
    · subst σ
      simp [vacancyScalarSector, vacancyScalarSpin, spinWeight, spinEntry, sc]
    · have hz : spinWeight R σ (vacancyScalarSpin N) = 0 := by
        by_contra hn
        apply hs
        exact funext fun i => (RowRotation.spinWeight_scalar_iff R hn i).2 rfl
      simp [vacancyScalarSector, hz, hs]
  · intro τ _ hτ
    simp [vacancyScalarSector, hτ]
  · simp

private theorem scalar_rest_fixed {v : x.H.E} {N : ℕ} {f : Shell N → ℂ}
    (hw : x.F.wave N v =ᵐ[volume] vacancyScalarSector f)
    (hz : ∀ j, j ≠ N → x.F.wave j v =ᵐ[volume] 0)
    (hinv : ∀ g k, f (shell g k) = f k) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    x.F.boost A v = v := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro j
  let L := vacancyLorentzRotation A hA
  by_cases hj : j = N
  · subst j
    have hmp := (vacancyShellIsometry_measurePreserving L.val.symm N).quasiMeasurePreserving
    filter_upwards [wave_boost_rest x.F A hA N v, hmp.ae hw, hw] with k hrot h₁ h₂
    have h₁' : x.F.wave N v (vacancyShellIsometry L.val.symm N k) =
        vacancyScalarSector f (vacancyShellIsometry L.val.symm N k) := h₁
    funext σ
    rw [hrot σ, h₁', spinMix_scalar, h₂]
    have hr : L.val.symm = spatial (vacancySpatialRotationMatrix L)⁻¹ := by
      rw [spatial_inv, spatial_rotationMatrix]
    rw [hr]
    change vacancyScalarSector f (shell (vacancySpatialRotationMatrix L)⁻¹ k) σ =
      vacancyScalarSector f k σ
    simp only [vacancyScalarSector, hinv]
  · have hmp := (vacancyShellIsometry_measurePreserving L.val.symm j).quasiMeasurePreserving
    filter_upwards [wave_boost_rest x.F A hA j v, hmp.ae (hz j hj), hz j hj] with k hrot h₁ h₂
    have h₁' : x.F.wave j v (vacancyShellIsometry L.val.symm j k) = 0 := h₁
    funext σ
    rw [hrot σ, h₁', h₂]
    simp [spinMix]

set_option maxHeartbeats 1200000 in
/-- A residual ball in the exact price window supplies a normalized high row
that is fixed by every physical rest rotation. All other occupations vanish. -/
theorem normalized_high_packet
    (ha : 0 < a) (hε : 0 < ε)
    (hm : 3 * bandwidth R ≤ a ^ (-1 / 2 : ℝ) - (20 * a ^ (3 / 4 : ℝ))⁻¹)
    (hr : ∀ z : Space3 × Shell n, z ∈ Metric.ball (0, K) ε → ∀ i,
      3 * bandwidth R < frequency c (z.2 i))
    (hrow : ∀ t ∈ Metric.ball (0, K) ε,
      Body.row p c a false true t.1 t.2 (vacancyScalarSpin n) ∧ Body.price p c a true t.2 ∈ U) :
    ∃ (v : (housingHighFock x R).E) (α : ℝ), 0 < α ∧ ‖v‖ = 1 ∧
      (∀ j, j ≠ n + 3 → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) ∧
      x.F.wave (n + 3) (v : x.H.E) =ᵐ[volume]
        Body.sectionWave p x a false true U (fun q k σ => (α : ℂ) * coefficient K ε q k σ) ∧
      ∀ (A : Lorentz), A.L (1, 0) = (1, 0) → x.F.boost A (v : x.H.E) = (v : x.H.E) := by
  let f := averagedPacket c a K ε
  have hb := realPacket_bounds c a K ε
  have hbase : MemLp (fun k => (realPacket c a K ε k : ℂ)) 2 volume := by
    simpa only [realPacket_cast] using (packet_memLp c ha false K hε)
  have hLp : MemLp f 2 volume := average_memLp (realPacket_measurable c a K ε)
    (fun k => (hb k).1) (fun k => (hb k).2) hbase
  obtain ⟨v, hw, hz⟩ := vacancyFock_singleSector x.F
    (vacancyScalarSector_valid hLp (averagedPacket_perm c a K ε))
  have high : v ∈ QG.Scalar.Fields.sharpOffBand (housingSectors x) (housingFrequencyBand (c := c) R) := by
    apply QG.Scalar.Fields.sharpOffBand_mem_of_wave _ (housingFrequencyBand_measurable R)
    intro j
    by_cases hj : j = n + 3
    · subst j
      filter_upwards [hw] with w h σ hn i hi
      apply hn
      change x.F.wave (n + 3) v w σ = 0
      rw [h]
      have hzero : average (realPacket c a K ε) w = 0 := by
        apply average_zero
        intro g
        have hlow : frequency c (shell g⁻¹ w i) ≤ 3 * bandwidth R := by
          rw [frequency_shell]
          exact hi
        simp only [realPacket, packet_above (fun h => housingMarker_above ha hm) hr ⟨i, hlow⟩, Complex.zero_re]
      simp [vacancyScalarSector, f, averagedPacket, hzero]
    · filter_upwards [hz j hj] with w h σ hn i _
      exact (hn (congrFun h σ)).elim
  have hv : v ≠ 0 := by
    intro hv₀
    have he := (vacancyFock_pairing x.F hw hw hz).trans (vacancyScalarSector_L2 hLp hLp)
    rw [hv₀, inner_zero_left] at he
    have hzLp : hLp.toLp f = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp he.symm
    have hz' := hLp.coeFn_toLp
    rw [hzLp] at hz'
    exact averagedPacket_not_ae_zero c ha K hε (hz'.symm.trans (Lp.coeFn_zero ℂ 2 volume))
  let α : ℝ := ‖v‖⁻¹
  let z : (housingHighFock x R).E := (α : ℂ) • ⟨v, high⟩
  have hα : 0 < α := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hzNorm : ‖z‖ = 1 := by
    change ‖(α : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  refine ⟨z, α, hα, hzNorm, ?_, ?_, ?_⟩
  · intro j hj
    filter_upwards [(housingSectors x).wave_smul j (α : ℂ) v, hz j hj] with w h₁ h₂
    change x.F.wave j ((α : ℂ) • v) w = (α : ℂ) • x.F.wave j v w at h₁
    change x.F.wave j ((α : ℂ) • v) w = 0
    rw [h₁, h₂, Pi.zero_apply, smul_zero]
  · rw [sectionWave_smul]
    have hw' := hw.trans (EventuallyEq.of_eq (sectionWave_average (x := x) hrow).symm)
    filter_upwards [(housingSectors x).wave_smul (n + 3) (α : ℂ) v, hw'] with w h₁ h₂
    change x.F.wave (n + 3) ((α : ℂ) • v) w = (α : ℂ) • x.F.wave (n + 3) v w at h₁
    change x.F.wave (n + 3) ((α : ℂ) • v) w = _
    rw [h₁, h₂]
    rfl
  · intro A hA
    change x.F.boost A ((α : ℂ) • v) = (α : ℂ) • v
    rw [map_smul, scalar_rest_fixed hw hz (fun g k => by simp only [f, averagedPacket, average_rotate]) A hA]

end HousingHaar

end QG.Scalar.Records
