import QG.Scalar.Scattering.Collision.Mixed.MixedPacketDisintegration

/-! Measurable representatives for the canonical Wick lift. -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private appendMomentum from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea
open private appendMomentum_smul measurable_activeInvariantWave measurable_invariant_wave
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalCanonicalEntry
open private sum_lifted_by_spectators from QG.Scalar.Scattering.Collision.Occupation.FixedTotalCanonicalCount

private theorem occupationSpectralMeasure_eq_bind (n : ℕ) :
    occupationSpectralMeasure n = (volume : Measure Four).bind (occupationFibreMeasure n) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [Measure.lintegral_bind (measurable_occupationFibreMeasure n).aemeasurable hF.aemeasurable,
    lintegral_occupationSpectralMeasure n hF]
  simp_rw [lintegral_occupationFibreMeasure n _ hF]

private theorem ae_occupationFibre_of_spectral (n : ℕ) {p : Shell (2+n) → Prop}
    (h : ∀ᵐ q ∂occupationSpectralMeasure n, p q) :
    ∀ᵐ P : Four, ∀ᵐ q ∂occupationFibreMeasure n P, p q := by
  rw [occupationSpectralMeasure_eq_bind] at h
  exact Measure.ae_ae_of_ae_bind (measurable_occupationFibreMeasure n).aemeasurable h

private theorem physicalSpectatorMarginal_quasi {c : Constants} {x : Realized c}
    (p : Packets x) (a b n m : ℕ) {π : SpectatorShells a b n → Shell (2+m)}
    (hπ : ∀ P, QuasiMeasurePreserving π (fixedTotalSpectatorMeasure a b n P)
      (occupationFibreMeasure m P)) :
    QuasiMeasurePreserving π (physicalSpectatorMeasure p a b n) (occupationSpectralMeasure m) := by
  refine ⟨(hπ 0).measurable, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
  rw [Measure.map_apply (hπ 0).measurable hs, physicalSpectatorMeasure_eq, Measure.smul_apply,
    Measure.bind_apply ((hπ 0).measurable hs) (measurable_fixedTotalSpectatorMeasure a b n).aemeasurable]
  have h := ae_occupationFibre_of_spectral m (p := fun q => q ∉ s)
    (measure_eq_zero_iff_ae_notMem.mp hnull)
  have hzero : ∀ᵐ P : Four, fixedTotalSpectatorMeasure a b n P (π ⁻¹' s) = 0 :=
    h.mono fun P hP => (hπ P).preimage_null (measure_eq_zero_iff_ae_notMem.mpr hP)
  rw [lintegral_congr_ae hzero, lintegral_zero, smul_zero]

private theorem inverseMomentum_quasi (c : Constants) (m : ℕ) :
    QuasiMeasurePreserving (fun q : Shell (2+m) => c.hbar⁻¹ • q)
      (occupationSpectralMeasure m) volume := by
  refine (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+m)))
    (inv_ne_zero c.quantum.ne')).mono_left ?_
  exact withDensity_absolutelyContinuous _ _

private theorem cartesianToPhysicalSpectators_quasi {c : Constants} {x : Realized c}
    (p : Packets x) (a b n : ℕ) :
    QuasiMeasurePreserving (fun z : (Shell (2+a) × Shell (2+b)) × Shell n =>
      appendSharedSpectators a b n (z.1, c.hbar • z.2))
      ((p.measure (2+a) (2+b)).prod volume) (physicalSpectatorMeasure p a b n) := by
  let μ := p.measure (2+a) (2+b)
  let activeMeasureSigmaFinite : SigmaFinite μ :=
    conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  have hk : QuasiMeasurePreserving (fun k : Shell n => c.hbar • k) volume
      (spectatorMomentumMeasure n) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [← spectatorMomentumMeasure_withDensity_jac_sq]
    exact withDensity_absolutelyContinuous _ _
  have hmap : MeasurePreserving (appendSharedSpectators a b n)
      (μ.prod (spectatorMomentumMeasure n)) (physicalSpectatorMeasure p a b n) :=
    ⟨measurable_appendSharedSpectators a b n, rfl⟩
  exact hmap.quasiMeasurePreserving.comp (MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id μ).quasiMeasurePreserving hk)

private def measurableFockWave {c : Constants} (x : Realized c) (v : x.H.E)
    (m : ℕ) : Sector (2+m) :=
  fun q i => ((x.F.valid (2+m) v).1 i).aestronglyMeasurable.aemeasurable.mk
    (fun k => x.F.wave (2+m) v k i) q

private theorem measurable_measurableFockWave {c : Constants} (x : Realized c) (v : x.H.E)
    (m : ℕ) (i : Spins (2+m)) : Measurable (fun q => measurableFockWave x v m q i) :=
  ((x.F.valid (2+m) v).1 i).aestronglyMeasurable.aemeasurable.measurable_mk

private theorem ae_measurableFockWave {c : Constants} (x : Realized c) (v : x.H.E)
    (m : ℕ) : x.F.wave (2+m) v =ᵐ[volume] measurableFockWave x v m :=
  (ae_all_iff.mpr fun i => ((x.F.valid (2+m) v).1 i).aestronglyMeasurable.aemeasurable.ae_eq_mk).mono
    fun _ h => funext h

private theorem ae_invariant_measurableFockWave {c : Constants} (x : Realized c) (v : x.H.E)
    (m : ℕ) : ∀ᵐ P : Four, invariant c (x.F.wave (2+m) v) =ᵐ[occupationFibreMeasure m P]
      invariant c (measurableFockWave x v m) :=
  ae_occupationFibre_of_spectral m <|
    ((inverseMomentum_quasi c m).ae (ae_measurableFockWave x v m)).mono fun q h => by
      funext i
      exact congrArg (fun w : Spins (2+m) → ℂ => (jac c q : ℂ) * w i) h

private def representativeSpectatorEntry (c : Constants) (M : BlockLaw) (a b n : ℕ)
    (u v : ∀ m, Sector (2+m)) (i : Spins (2+a)) (j : Spins (2+b)) (l : Spins n)
    (z : (Shell (2+a) × Shell (2+b)) × Shell n) : ℂ :=
  conj (activeInvariantWave c b n v z.1.2 z.2 j l) * M (2+a) (2+b) z.1.1 z.1.2 i j *
    activeInvariantWave c a n u z.1.1 z.2 i l

private theorem ae_representativeSpectatorEntry {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (a b n : ℕ) (u v : x.H.E) (i : Spins (2+a)) (j : Spins (2+b)) (l : Spins n) :
    cartesianSpectatorEntry x M a b n u v i j l =ᵐ[(p.measure (2+a) (2+b)).prod volume]
      representativeSpectatorEntry c M a b n (measurableFockWave x u) (measurableFockWave x v) i j l := by
  have hA := cartesianToPhysicalSpectators_quasi p a b n
  have hL := physicalSpectatorMarginal_quasi p a b n (a+n) (fixedTotalSpectatorMeasure_fst_quasi a b n)
  have hR := physicalSpectatorMarginal_quasi p a b n (b+n) (fixedTotalSpectatorMeasure_snd_quasi a b n)
  have hu := hA.ae (hL.ae ((inverseMomentum_quasi c (a+n)).ae (ae_measurableFockWave x u (a+n))))
  have hv := hA.ae (hR.ae ((inverseMomentum_quasi c (b+n)).ae (ae_measurableFockWave x v (b+n))))
  filter_upwards [hu, hv] with z hz hw
  change x.F.wave (2+(a+n)) u (c.hbar⁻¹ • appendMomentum a n z.1.1 (c.hbar • z.2)) =
    measurableFockWave x u (a+n) (c.hbar⁻¹ • appendMomentum a n z.1.1 (c.hbar • z.2)) at hz
  change x.F.wave (2+(b+n)) v (c.hbar⁻¹ • appendMomentum b n z.1.2 (c.hbar • z.2)) =
    measurableFockWave x v (b+n) (c.hbar⁻¹ • appendMomentum b n z.1.2 (c.hbar • z.2)) at hw
  rw [appendMomentum_smul, inv_smul_smul₀ c.quantum.ne'] at hz hw
  simp only [cartesianSpectatorEntry, representativeSpectatorEntry, ← activeInvariantWave_fock]
  unfold activeInvariantWave
  simp only [hz, hw]

private theorem measurable_representativeSpectatorEntry (c : Constants) (M : BlockLaw) (a b n : ℕ)
    (u v : ∀ m, Sector (2+m)) (i : Spins (2+a)) (j : Spins (2+b)) (l : Spins n)
    (hM : Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hu : ∀ k, Measurable (fun q => u (a+n) q k)) (hv : ∀ k, Measurable (fun q => v (b+n) q k)) :
    Measurable (representativeSpectatorEntry c M a b n u v i j l) := by
  let Z := (Shell (2+a) × Shell (2+b)) × Shell n
  have hPL : Measurable (fun z : Z => (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
  have hPR : Measurable (fun z : Z => (z.1.2, z.2)) := measurable_fst.snd.prodMk measurable_snd
  have hL : Measurable (fun z : Z => activeInvariantWave c a n u z.1.1 z.2 i l) := by
    change Measurable ((fun q : Shell (2+a) × Shell n => activeInvariantWave c a n u q.1 q.2 i l) ∘
      (fun z : Z => (z.1.1, z.2)))
    exact (measurable_activeInvariantWave c a n u hu i l).comp hPL
  have hR : Measurable (fun z : Z => activeInvariantWave c b n v z.1.2 z.2 j l) := by
    change Measurable ((fun q : Shell (2+b) × Shell n => activeInvariantWave c b n v q.1 q.2 j l) ∘
      (fun z : Z => (z.1.2, z.2)))
    exact (measurable_activeInvariantWave c b n v hv j l).comp hPR
  have hK : Measurable (fun z : Z => M (2+a) (2+b) z.1.1 z.1.2 i j) := (hM.comp measurable_fst)
  change Measurable (fun z : Z => conj (activeInvariantWave c b n v z.1.2 z.2 j l) *
    M (2+a) (2+b) z.1.1 z.1.2 i j * activeInvariantWave c a n u z.1.1 z.2 i l)
  exact ((Complex.continuous_conj.measurable.comp hR).mul hK).mul hL

set_option maxHeartbeats 500000 in
/-- Absolute Cartesian integrability supplies the fixed-total pairing and its global
integrability for the original Fock waves. -/
theorem lifted_eq_integral_fixedTotalLifted_of_cartesian {c : Constants} {x : Realized c}
    (p : Packets x) (M : BlockLaw) (a b n : ℕ) (u v : x.H.E)
    (hM : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hC : ∀ i j l, Integrable (cartesianSpectatorEntry x M a b n u v i j l)
      ((p.measure (2+a) (2+b)).prod volume)) :
    let F (P : Four) := fixedTotalLifted M P a b n
      (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v))
    lifted p M (2+a) (2+b) n u v = (conservingNormalization.toReal : ℂ) * (∫ P, F P) ∧
      Integrable F volume := by
  let u₀ := measurableFockWave x u
  let v₀ := measurableFockWave x v
  let U (m : ℕ) := invariant c (u₀ m)
  let V (m : ℕ) := invariant c (v₀ m)
  let C := cartesianSpectatorEntry x M a b n u v
  let C₀ := representativeSpectatorEntry c M a b n u₀ v₀
  let μ := p.measure (2+a) (2+b)
  let activeMeasureSigmaFinite : SigmaFinite μ :=
    conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  have hu₀ := measurable_measurableFockWave x u (a+n)
  have hv₀ := measurable_measurableFockWave x v (b+n)
  have hU := measurable_invariant_wave c (u₀ (a+n)) hu₀
  have hV := measurable_invariant_wave c (v₀ (b+n)) hv₀
  have hF (i j) : Measurable (fixedTotalEntry M a b n U V i j) := by
    unfold fixedTotalEntry
    apply Finset.measurable_sum
    intro l _
    exact ((Complex.continuous_conj.measurable.comp ((hV _).comp measurable_snd)).mul
      ((hM i j).comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
        ((measurable_spectatorActiveShell b n).comp measurable_snd)))).mul ((hU _).comp measurable_fst)
  have hG (i j) : Measurable (fun z => ∑ l, C₀ i j l z) :=
    Finset.measurable_sum _ fun l _ => measurable_representativeSpectatorEntry c M a b n u₀ v₀
      i j l (hM i j) hu₀ hv₀
  have he (i j) := physicalSpectatorMeasure_cartesian p a b n (hF i j) (hG i j)
    (fun z k => by simpa only [C₀, representativeSpectatorEntry] using
      fixedTotalEntry_appendSharedSpectators c M a b n u₀ v₀ i j z k)
  have hAE (i j l) : C i j l =ᵐ[μ.prod volume] C₀ i j l :=
    ae_representativeSpectatorEntry p M a b n u v i j l
  have hC₀ (i j l) : Integrable (C₀ i j l) (μ.prod volume) := (hC i j l).congr (hAE i j l)
  have hI (i j) := (he i j).1.mpr (integrable_finsetSum _ (fun l _ => hC₀ i j l))
  have hJ (i j) := (integral_physicalSpectatorMeasure p a b n (hF i j) (hI i j)).2.1
  have hMeasInt : Integrable (fun P => fixedTotalLifted M P a b n U V) volume := by
    unfold fixedTotalLifted
    exact (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hJ i j))).const_mul _
  have hAgree : (fun P => fixedTotalLifted M P a b n
      (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v)))
      =ᵐ[volume] fun P => fixedTotalLifted M P a b n U V := by
    filter_upwards [ae_invariant_measurableFockWave x u (a+n), ae_invariant_measurableFockWave x v (b+n)]
      with P hu hv
    exact fixedTotalLifted_congr_ae M a b n P hu hv
  refine ⟨?_, hMeasInt.congr hAgree.symm⟩
  rw [integral_congr_ae hAgree, ← integral_fixedTotalLifted p M a b n U V hM hU hV hI]
  have hnest (l) : (∫ k, ∫ z, contraction (M (2+a) (2+b))
      (spectator x u k l) (spectator x v k l) z ∂μ) =
      ∑ i, ∑ j, ∫ z, C i j l z ∂μ.prod volume := by
    have hsum : Integrable (fun z => ∑ i, ∑ j, C i j l z) (μ.prod volume) :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hC i j l))
    change (∫ k, ∫ z, ∑ i, ∑ j, C i j l (z,k) ∂μ) = _
    rw [← integral_prod_symm _ hsum,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hC i j l))]
    simp_rw [integral_finsetSum _ (fun j _ => hC _ j l)]
    rfl
  have hcart (i j) : (∫ z, fixedTotalEntry M a b n U V i j z ∂physicalSpectatorMeasure p a b n) =
      ∑ l, ∫ z, C i j l z ∂μ.prod volume := by
    rw [(he i j).2, integral_finsetSum _ (fun l _ => hC₀ i j l)]
    exact Finset.sum_congr rfl fun l _ => integral_congr_ae (hAE i j l).symm
  have hs : (∑ i, ∑ j, ∫ z, fixedTotalEntry M a b n U V i j z ∂physicalSpectatorMeasure p a b n) =
      ∑ l : Spins n, ∫ k, ∫ z, contraction (M (2+a) (2+b))
        (spectator x u k l) (spectator x v k l) z ∂μ := by
    simp_rw [hcart, hnest]
    calc
      _ = ∑ i, ∑ l, ∑ j, ∫ z, C i j l z ∂μ.prod volume :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hs, lifted, ite_eq_left (by omega : 2 ≤ 2+a ∧ 2 ≤ 2+b)]
  norm_cast
  rw [Nat.add_assoc 2 a n, Nat.add_assoc 2 b n]

/-- Integrate the fixed-total lift with the original wave representatives, using
only measurability of the kernel and absolute Cartesian entry integrability. -/
theorem liftElement_eq_integral_fixedTotalLiftElement_of_cartesian {c : Constants} {x : Realized c}
    (p : Packets x) (M : BlockLaw) (N : ℕ) (u v : x.H.E)
    (hM : ∀ a b i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hC : ∀ a b n, a+n ≤ N → b+n ≤ N → ∀ i j l,
      Integrable (cartesianSpectatorEntry x M a b n u v i j l)
        ((p.measure (2+a) (2+b)).prod volume)) :
    let F (P : Four) := fixedTotalLiftElement M P N
      (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v))
    liftElement p M (N+2) u v = (conservingNormalization.toReal : ℂ) * (∫ P, F P) ∧
      Integrable F volume := by
  let F (a b n : ℕ) (P : Four) := fixedTotalLifted M P a b n
    (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v))
  let R (n : ℕ) := Finset.range (N-n+1)
  have hBound (n) (hn : n ∈ Finset.range (N+1)) (a) (ha : a ∈ R n) : a+n ≤ N := by
    simp only [R, Finset.mem_range] at hn ha
    omega
  have hBlock (n : ℕ) (hn : n ∈ Finset.range (N+1)) (a b : ℕ) (ha : a ∈ R n) (hb : b ∈ R n) :=
    lifted_eq_integral_fixedTotalLifted_of_cartesian p M a b n u v (hM a b)
      (hC a b n (hBound n hn a ha) (hBound n hn b hb))
  have hInt (n) (hn : n ∈ Finset.range (N+1)) (a b) (ha : a ∈ R n) (hb : b ∈ R n) :
      Integrable (F a b n) volume := (hBlock n hn a b ha hb).2
  have hIntB (n) (hn : n ∈ Finset.range (N+1)) (a) (ha : a ∈ R n) :
      Integrable (fun P => ∑ b ∈ R n, F a b n P) volume :=
    integrable_finsetSum _ fun b hb => hInt n hn a b ha hb
  have hIntA (n) (hn : n ∈ Finset.range (N+1)) :
      Integrable (fun P => ∑ a ∈ R n, ∑ b ∈ R n, F a b n P) volume :=
    integrable_finsetSum _ fun a ha => hIntB n hn a ha
  refine ⟨?_, integrable_finsetSum _ hIntA⟩
  change liftElement p M (N+2) u v = (conservingNormalization.toReal : ℂ) *
    (∫ P, ∑ n ∈ Finset.range (N+1), ∑ a ∈ R n, ∑ b ∈ R n, F a b n P)
  rw [sum_lifted_by_spectators, integral_finsetSum _ hIntA, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_finsetSum _ (hIntB n hn), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (fun b hb => hInt n hn a b ha hb), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => (hBlock n hn a b ha hb).1

end QG.Scalar.Scattering

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.LogMass

open private measurable_massVelocityDensity ae_massCutRestSectionIntegrand
  fixedTotalLiftElement_eq_zero_outside from QG.Scalar.Scattering.Collision.Mixed.MixedPacketDisintegration

/-- Absolute integrability of the Cartesian spectator entries suffices to
integrate the common mass-cut sections and recover the canonical lift. -/
theorem liftElement_eq_integral_massCutRestSectionIntegrand_of_cartesian
    {c : Constants} {x : Realized c} (p : Packets x) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) (N : ℕ)
    (u v : massCutFock x massFloor)
    (hM : ∀ a b i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hC : ∀ a b n, a+n ≤ N → b+n ≤ N → ∀ i j l,
      Integrable (cartesianSpectatorEntry x M a b n u.val v.val i j l)
        ((p.measure (2+a) (2+b)).prod volume)) :
    liftElement p M (N+2) u.val v.val =
        (∫ t, massCutRestSectionIntegrand x ϑ hFloor M N u v t ∂velocityMassBaseMeasure) ∧
      Integrable (massCutRestSectionIntegrand x ϑ hFloor M N u v) velocityMassBaseMeasure := by
  let U (n : ℕ) := invariant c (x.F.wave (2+n) u.val)
  let V (n : ℕ) := invariant c (x.F.wave (2+n) v.val)
  let F (P : Four) := fixedTotalLiftElement M P N U V
  obtain ⟨hLift, hF⟩ := liftElement_eq_integral_fixedTotalLiftElement_of_cartesian p M N u.val v.val hM hC
  have hFnorm : Integrable F (conservingNormalization • volume.restrict futureCone) :=
    hF.restrict.smul_measure (by unfold conservingNormalization; exact ENNReal.ofReal_ne_top)
  have hmap := measurePreserving_massVelocityTotal ϑ
  have hPull := hmap.integrable_comp_of_integrable hFnorm
  have hTop : ∀ᵐ t : VelocityMassBase ∂velocityMassBaseMeasure,
      ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hAE := ae_massCutRestSectionIntegrand x ϑ hFloor M N u v
  have hInt := (integrable_withDensity_iff_integrable_smul₀'
    (measurable_massVelocityDensity ϑ).aemeasurable hTop).mp hPull
  have hScale : ∀ t : VelocityMassBase,
      (ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)).toReal = velocityMassScale ϑ 0 t.1 ^ 2 :=
    fun _ => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨?_, hInt.congr (by simpa only [hScale, Function.comp_def, F, U, V] using hAE.symm)⟩
  calc
    _ = (conservingNormalization.toReal : ℂ) * ∫ P, F P := hLift
    _ = ∫ P, F P ∂conservingNormalization • volume.restrict futureCone := by
      rw [integral_smul_measure, Complex.real_smul,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun P hP => fixedTotalLiftElement_eq_zero_outside M P hP N U V)]
    _ = ∫ t, F (massVelocityTotal ϑ t) ∂velocityMassBaseMeasure.withDensity
          (fun t => ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)) := by
      rw [← hmap.map_eq]
      exact integral_map hmap.measurable.aemeasurable (hmap.map_eq ▸ hFnorm.aestronglyMeasurable)
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_massVelocityDensity ϑ) hTop]
      exact integral_congr_ae (by simpa only [hScale, F, U, V] using hAE.symm)

end QG.Scalar.Scattering.AnnularFrame
