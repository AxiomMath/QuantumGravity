import QG.Scalar.Scattering.Radial.OccupationRadialSector
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Scalar.Scattering.LowerClock.LiftIntegrability
import QG.Canonical.RadialForms

/-! The canonical radial action on active Fock sections at fixed Cartesian spectators. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants} {x : Realized c}

private theorem append_swap_volume_preserving (r n : ℕ) :
    MeasurePreserving (fun z : Shell n × Shell r => Fin.append z.2 z.1)
      ((volume : Measure (Shell n)).prod volume) volume :=
  (fin_append_volume_preserving (V := Space3) r n).comp Measure.measurePreserving_swap

private theorem append_update_left {r n : ℕ} (i : Spins r) (a : Spins n)
    (j : Fin r) (b : Component) :
    Fin.append (Function.update i j b) a = Function.update (Fin.append i a) (Fin.castAdd n j) b := by
  funext l
  refine Fin.addCases (fun k => ?_) (fun k => ?_) l
  · by_cases h : k = j
    · subst k
      simp
    · simp [Function.update_of_ne, h]
  · have h : Fin.natAdd r k ≠ Fin.castAdd n j := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [Function.update_of_ne, h]

theorem spectator_cartesian_ordered (r n : ℕ) (v : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume, Ordered (cartesian c (spectator (r := r) x v k a)) := by
  let f (k : Shell n) : Sector r :=
    fun p i => x.F.wave (r + n) v (Fin.append p k) (Fin.append i a)
  have hLp : ∀ᵐ k : Shell n ∂volume, ∀ i, MemLp (fun p => f k p i) 2 volume := by
    rw [ae_all_iff]
    intro i
    have hp : MemLp (fun z : Shell n × Shell r => f z.1 z.2 i) 2
        ((volume : Measure (Shell n)).prod volume) :=
      ((x.F.valid (r + n) v).1 (Fin.append i a)).comp_measurePreserving
        (append_swap_volume_preserving r n)
    let F (z : Shell n × Shell r) := f z.1 z.2 i
    have hm := hp.aestronglyMeasurable
    have hpow := hm.enorm.pow_const (2 : ℕ)
    have hfin : (∫⁻ z, ‖F z‖ₑ ^ (2 : ℕ) ∂(volume : Measure (Shell n)).prod volume) < ⊤ := by
      simpa only [enorm_eq_self] using
        (hasFiniteIntegral_iff_enorm.mp (hp.integrable_enorm_pow (by decide : 2 ≠ 0)).hasFiniteIntegral)
    rw [lintegral_prod _ hpow] at hfin
    filter_upwards [hm.prodMk_left,
      ae_lt_top' hpow.lintegral_prod_right' hfin.ne] with k hk hki
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num) (by norm_num) hk]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hki
  have hScr := Measure.ae_ae_of_ae_prod
    ((append_swap_volume_preserving r n).quasiMeasurePreserving.ae (x.F.valid (r + n) v).2.2)
  filter_upwards [hLp, hScr] with k hkLp hkScr
  have he := ae_cartesian_invariant c (f k)
  refine ⟨fun i => MemLp.ae_eq (he.symm.mono fun p hp => congrFun hp i) (hkLp i), ?_⟩
  filter_upwards [he, hkScr] with p hp hs
  change ∀ i j, Screen (p j) (fun b => cartesian c (invariant c (f k)) p (Function.update i j b))
  rw [hp]
  intro i j
  have h := hs (Fin.append i a) (Fin.castAdd n j)
  simpa only [Fin.append_left, f, append_update_left] using h

theorem spectator_radial_principal (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    (m n : ℕ) (v : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume,
      HasPrincipalValue c ϑ width (spectator (r := 2 + m) x v k a) :=
  (spectator_cartesian_ordered (2 + m) n v a).mono fun _ hk =>
    (occupationRadialProduct_principal c ϑ hw _ (memLp_occupationRestWave_of_ordered c ϑ m hk)).1

private theorem lintegral_cartesian_spectator_norm (r n : ℕ) (v : x.H.E) :
    (∑ a : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell r,
      ENNReal.ofReal (∑ i, ‖cartesian c (spectator x v k a) p i‖ ^ 2)) =
      ∫⁻ p : Shell (r + n), ENNReal.ofReal (∑ i, ‖x.F.wave (r + n) v p i‖ ^ 2) := by
  let W (p : Shell (r + n)) (j : Spins (r + n)) := ENNReal.ofReal (‖x.F.wave (r + n) v p j‖ ^ 2)
  have hW (j : Spins (r + n)) : AEMeasurable (fun p => W p j) volume :=
    (((x.F.valid (r + n) v).1 j).aestronglyMeasurable.aemeasurable.norm.pow_const 2).ennreal_ofReal
  let P := append_swap_volume_preserving r n
  have hcol (j : Spins (r + n)) :
      (∫⁻ k : Shell n, ∫⁻ p : Shell r, W (Fin.append p k) j) = ∫⁻ z, W z j := by
    calc
      _ = ∫⁻ z : Shell n × Shell r, W (Fin.append z.2 z.1) j ∂(volume : Measure (Shell n)).prod volume :=
        (lintegral_prod _ ((hW j).comp_quasiMeasurePreserving P.quasiMeasurePreserving)).symm
      _ = _ := by
        rw [← P.map_eq, lintegral_map' (by rw [P.map_eq]; exact hW j) P.measurable.aemeasurable]
  have hout (a : Spins n) :
      (∫⁻ k : Shell n, ∫⁻ p : Shell r,
        ENNReal.ofReal (∑ i, ‖cartesian c (spectator x v k a) p i‖ ^ 2)) =
        ∑ i : Spins r, ∫⁻ p : Shell (r + n), W p (Fin.append i a) := by
    calc
      _ = ∫⁻ k : Shell n, ∫⁻ p : Shell r, ∑ i : Spins r, W (Fin.append p k) (Fin.append i a) := by
        apply lintegral_congr
        intro k
        let f : Sector r := fun p i => x.F.wave (r + n) v (Fin.append p k) (Fin.append i a)
        apply lintegral_congr_ae
        filter_upwards [ae_cartesian_invariant c f] with p hp
        change ENNReal.ofReal (∑ i, ‖cartesian c (invariant c f) p i‖ ^ 2) = _
        rw [hp, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖f p i‖)]
      _ = ∑ i : Spins r, ∫⁻ k : Shell n, ∫⁻ p : Shell r, W (Fin.append p k) (Fin.append i a) := by
        let U (i : Spins r) (z : Shell n × Shell r) := W (Fin.append z.2 z.1) (Fin.append i a)
        have hU (i : Spins r) : AEMeasurable (U i) ((volume : Measure (Shell n)).prod volume) :=
          (hW _).comp_quasiMeasurePreserving P.quasiMeasurePreserving
        have hsum : AEMeasurable (fun z => ∑ i, U i z) ((volume : Measure (Shell n)).prod volume) :=
          Finset.aemeasurable_fun_sum _ (fun i _ => hU i)
        calc
          _ = ∫⁻ z, ∑ i, U i z ∂(volume : Measure (Shell n)).prod volume :=
            (lintegral_prod _ hsum).symm
          _ = _ := by
            rw [lintegral_finsetSum' _ (fun i _ => hU i)]
            exact Finset.sum_congr rfl fun i _ => lintegral_prod _ (hU i)
      _ = _ := Finset.sum_congr rfl fun i _ => hcol (Fin.append i a)
  simp_rw [hout, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖x.F.wave (r + n) v _ i‖)]
  change (∑ a : Spins n, ∑ i : Spins r, ∫⁻ p : Shell (r + n), W p (Fin.append i a)) =
    ∫⁻ p : Shell (r + n), ∑ i : Spins (r + n), W p i
  rw [lintegral_finsetSum' _ (fun i _ => hW i), Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fin.appendEquiv (α := Component) r n).sum_comp
    (fun j => ∫⁻ p : Shell (r + n), W p j)

/-- The active physical square bound holds with all spectator momenta and spins. -/
theorem lintegral_spectator_radial_norm_sq_le (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (m n : ℕ) (v : x.H.E) :
    (∑ a : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
      ENNReal.ofReal (∑ i, ‖cartesian c
        (Canonical.LogMass.transform ϑ width (spectator x v k a)) p i‖ ^ 2)) ≤
      ENNReal.ofReal (occupationRadialBound ϑ ^ 2) *
        ∫⁻ p : Shell ((2+m)+n), ENNReal.ofReal (∑ i, ‖x.F.wave ((2+m)+n) v p i‖ ^ 2) := by
  rw [← lintegral_cartesian_spectator_norm (2 + m) n v, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  exact (spectator_cartesian_ordered (2 + m) n v a).mono fun _ hk =>
    (occupationRadialTransform_memLp_norm c ϑ hw hk).2

private abbrev RestBase (m : ℕ) := Space3 × Shell (2 + m)

private abbrev SpectatorRest (m n : ℕ) := (Shell n × RestBase m) × ℝ

private def restBaseVolume (m : ℕ) : Measure (RestBase m) :=
  (volume : Measure Space3).prod (occupationRestMeasure m)

private instance (m : ℕ) : SFinite (restBaseVolume m) :=
  Measure.prod.instSFinite (μ := (volume : Measure Space3)) (ν := occupationRestMeasure m)

private instance (m : ℕ) : SFinite (occupationLogMassProduct m) :=
  Measure.prod.instSFinite (μ := restBaseVolume m) (ν := (volume : Measure ℝ))

private def spectatorRestVolume (m n : ℕ) : Measure (SpectatorRest m n) :=
  ((volume : Measure (Shell n)).prod (restBaseVolume m)).prod volume

private def restAssoc (m n : ℕ) : SpectatorRest m n ≃ᵐ Shell n × OccupationLogMassSpace m :=
  MeasurableEquiv.prodAssoc

private theorem restAssoc_preserving (m n : ℕ) :
    MeasurePreserving (restAssoc m n) (spectatorRestVolume m n)
      ((volume : Measure (Shell n)).prod (occupationLogMassProduct m)) :=
  measurePreserving_prodAssoc _ (restBaseVolume m) _

private def spectatorRestWave (ϑ : Cutoff) (m n : ℕ) (v : x.H.E) (a : Spins n)
    (z : SpectatorRest m n) (i : Spins (2+m)) : ℂ :=
  restWave ϑ z.1.2.1 z.1.2.2 (spectator x v z.1.1 a) z.2 i

private theorem aemeasurable_spectatorRestWave (ϑ : Cutoff) (m n : ℕ) (v : x.H.E)
    (a : Spins n) (i : Spins (2 + m)) :
    AEMeasurable (fun z => spectatorRestWave ϑ m n v a z i) (spectatorRestVolume m n) := by
  let chart (z : SpectatorRest m n) : OccupationLogMassSpace m := (z.1.2, z.2)
  let P (z : SpectatorRest m n) := momentumAt ϑ z.1.2.1 z.2
  let p (z : SpectatorRest m n) := occupationLogMassShell ϑ (chart z)
  let f (z : SpectatorRest m n) := Fin.append (c.hbar⁻¹ • p z) z.1.1
  have hQ : QuasiMeasurePreserving f (spectatorRestVolume m n) volume := by
    have hvol : occupationPacketMeasure m ≪ (volume : Measure (Shell (2+m))) :=
      withDensity_absolutelyContinuous _ _
    have hpQ := (quasiMeasurePreserving_occupationLogMassShell ϑ m).mono_right hvol
    have hs := (quasiMeasurePreserving_smul (volume : Measure (Shell (2+m)))
      (inv_ne_zero c.quantum.ne')).comp hpQ
    exact (append_swap_volume_preserving (2 + m) n).quasiMeasurePreserving.comp
      ((MeasureTheory.QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n))) hs).comp
        (restAssoc_preserving m n).quasiMeasurePreserving)
  have hp : Measurable p := (measurable_occupationLogMassShell ϑ m).comp
    (measurable_fst.snd.prodMk measurable_snd)
  have hd : Measurable (fun z : SpectatorRest m n =>
      (halfDensity (2+m) (massAt ϑ z.2) (P z).1 : ℂ)) := by
    unfold halfDensity P momentumAt massAt
    fun_prop
  have hj : Measurable (fun z : SpectatorRest m n => (jac c (p z) : ℂ)) := by
    have h : Measurable (fun p : Shell (2+m) => (jac c p : ℂ)) := by
      unfold jac
      fun_prop
    exact h.comp hp
  change AEMeasurable (fun z => (halfDensity (2+m) (massAt ϑ z.2) (P z).1 : ℂ) *
    transport (rest (P z)) (p z)
      (fun j => (jac c (p z) : ℂ) * x.F.wave ((2+m)+n) v (f z) (Fin.append j a)) i) _
  refine hd.aemeasurable.mul ?_
  unfold transport
  apply Finset.aemeasurable_fun_sum
  intro j _
  refine AEMeasurable.mul ?_ (hj.aemeasurable.mul ?_)
  · apply Measurable.aemeasurable
    apply Finset.measurable_prod
    intro l _
    cases hl : j l with
    | inr aj => cases i l <;> simp [componentTransport]
    | inl aj =>
      cases i l with
      | inr ai => simp [componentTransport]
      | inl ai =>
        rcases aj with ⟨a₁, a₂⟩
        rcases ai with ⟨b₁, b₂⟩
        simp only [componentTransport]
        unfold screenTransport rest boostTo nullVec invariantMass minkowski
        unfold P momentumAt massAt
        fun_prop
  · exact AEMeasurable.comp_quasiMeasurePreserving
      ((x.F.valid ((2+m)+n) v).1 (Fin.append j a)).aestronglyMeasurable.aemeasurable hQ

private theorem lintegral_full_sector_norm_lt_top (r : ℕ) (v : x.H.E) :
    (∫⁻ p : Shell r, ENNReal.ofReal (∑ i, ‖x.F.wave r v p i‖ ^ 2)) < ⊤ := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]
  have hLp (i : Spins r) := (x.F.valid r v).1 i
  rw [lintegral_finsetSum' _ (fun i _ => (hLp i).aestronglyMeasurable.enorm.pow_const 2)]
  exact ENNReal.sum_lt_top.mpr fun i _ => by
    simpa only [enorm_eq_self] using
      (hasFiniteIntegral_iff_enorm.mp ((hLp i).integrable_enorm_pow (by decide : 2 ≠ 0)).hasFiniteIntegral)

private theorem memLp_two_of_lintegral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} (hF : AEMeasurable F μ)
    (hfin : (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂μ) < ⊤) : MemLp F 2 μ := by
  apply MemLp.ae_eq hF.ae_eq_mk.symm
  rw [memLp_two_iff_ofReal_sq hF.measurable_mk]
  exact (lintegral_congr_ae
    (hF.ae_eq_mk.symm.fun_comp (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ 2)))).trans_lt hfin

private theorem memLp_spectatorRestWave (ϑ : Cutoff) (m n : ℕ) (v : x.H.E)
    (a : Spins n) (i : Spins (2 + m)) :
    MemLp (fun z => spectatorRestWave ϑ m n v a z i) 2 (spectatorRestVolume m n) := by
  let U (z : SpectatorRest m n) := spectatorRestWave ϑ m n v a z i
  have ha : AEMeasurable U (spectatorRestVolume m n) := aemeasurable_spectatorRestWave ϑ m n v a i
  have hfin : (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂spectatorRestVolume m n) < ⊤ := by
    calc
      _ = ∫⁻ k : Shell n, ∫⁻ y : OccupationLogMassSpace m,
          ENNReal.ofReal (‖U ((k, y.1), y.2)‖ ^ 2) ∂occupationLogMassProduct m := by
        let e := restAssoc m n
        let hP := (restAssoc_preserving m n).symm e
        let f (z : Shell n × OccupationLogMassSpace m) := ENNReal.ofReal (‖U (e.symm z)‖ ^ 2)
        have hf : AEMeasurable f ((volume : Measure (Shell n)).prod (occupationLogMassProduct m)) :=
          ((ha.norm.pow_const 2).ennreal_ofReal).comp_quasiMeasurePreserving hP.quasiMeasurePreserving
        calc
          _ = ∫⁻ z, f z ∂(volume : Measure (Shell n)).prod (occupationLogMassProduct m) := by
            rw [← hP.map_eq, lintegral_map' (by rw [hP.map_eq]; exact (ha.norm.pow_const 2).ennreal_ofReal)
              hP.measurable.aemeasurable]
          _ = _ := lintegral_prod _ hf
      _ ≤ ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
          ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [spectator_cartesian_ordered (2 + m) n v a] with k hk
        rw [← lintegral_occupationRestWave_cartesian_norm_sq c ϑ m hk]
        exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (f := fun j =>
            ‖restWave ϑ y.1.1 y.1.2 (spectator x v k a) y.2 j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      _ ≤ ∑ a : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
          ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2) :=
        Finset.single_le_sum (f := fun a : Spins n =>
          ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
            ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2))
          (fun _ _ => bot_le) (Finset.mem_univ a)
      _ < ⊤ := by
        rw [lintegral_cartesian_spectator_norm (2 + m) n v]
        exact lintegral_full_sector_norm_lt_top (2 + m + n) v
  exact memLp_two_of_lintegral_sq ha hfin

private theorem occupationCoordinates_cartesian_quasi (c : Constants) (ϑ : Cutoff) (m : ℕ) :
    QuasiMeasurePreserving (fun p : Shell (2+m) => occupationLogMassCoordinates ϑ (c.hbar • p))
      volume (occupationLogMassProduct m) := by
  have hv : (volume : Measure (Shell (2+m))) ≪ occupationPacketMeasure m := by
    unfold occupationPacketMeasure
    apply withDensity_absolutelyContinuous'
    · apply Measurable.aemeasurable
      unfold onShell legMeasure
      fun_prop
    · filter_upwards [ae_shell_leg_ne_zero (2+m)] with p hp
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact Finset.prod_pos fun j _ => by
        unfold legMeasure
        exact inv_pos.mpr (by positivity [norm_pos_iff.mpr (hp j)])
  have h := (measurePreserving_occupationLogMassCoordinates ϑ m).quasiMeasurePreserving.mono hv
    (withDensity_absolutelyContinuous _ _)
  exact h.comp (quasiMeasurePreserving_smul _ c.quantum.ne')

private theorem measurable_radialReconstruct_with_parameter {X : Type*} [MeasurableSpace X]
    {m : ℕ} {p : X → Shell (2+m)} (hp : Measurable p) {f : X → Spins (2+m) → ℂ}
    (hf : ∀ i, Measurable (fun z => f z i)) (i : Spins (2+m)) :
    Measurable (fun z => radialReconstruct (p z) (f z) i) := by
  unfold radialReconstruct transport
  refine Measurable.div ?_ ?_
  · apply Finset.measurable_sum
    intro j _
    refine Measurable.mul ?_ (hf j)
    apply Finset.measurable_prod
    intro l _
    have h : Measurable (fun p : Shell (2+m) =>
        componentTransport (boostTo (total p)) (restShape p l) (j l) (i l)) := by
      cases j l with
      | inr a => cases i l <;> simp [componentTransport]
      | inl a =>
        cases i l with
        | inr b => simp [componentTransport]
        | inl b =>
          rcases a with ⟨a₁, a₂⟩
          rcases b with ⟨b₁, b₂⟩
          simp only [componentTransport]
          unfold screenTransport restShape rest boostTo total nullVec invariantMass minkowski
          fun_prop
    exact h.comp hp
  · have h : Measurable (fun p : Shell (2+m) =>
        (halfDensity (2+m) (invariantMass (total p)) (total p).1 : ℂ)) := by
      unfold halfDensity total nullVec invariantMass minkowski
      fun_prop
    exact h.comp hp

/-- After holding the Cartesian spectators fixed, the canonical invariant
output (evaluated at the active physical momenta `c.hbar • p`) has a jointly
measurable representative on the spectator/active Cartesian product. -/
theorem aemeasurable_spectator_radial (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    (m n : ℕ) (v : x.H.E) (a : Spins n) (i : Spins (2 + m)) :
    AEMeasurable (fun z : Shell n × Shell (2+m) =>
      Canonical.LogMass.transform ϑ width (spectator x v z.1 a) (c.hbar • z.2) i)
      ((volume : Measure (Shell n)).prod volume) := by
  let T := radialWidthOperator ϑ width
  let U (z : SpectatorRest m n) (j : Spins (2+m)) := spectatorRestWave ϑ m n v a z j
  let h (j : Spins (2+m)) := memLp_spectatorRestWave ϑ m n v a j
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
  let L (j : Spins (2+m)) : Lp ℂ 2 (spectatorRestVolume m n) :=
    radialProductOperator μ T ((h j).toLp fun z => U z j)
  let p (z : Shell n × Shell (2+m)) : Shell (2+m) := c.hbar • z.2
  let q (z : Shell n × Shell (2+m)) : SpectatorRest m n :=
    (restAssoc m n).symm (z.1, occupationLogMassCoordinates ϑ (p z))
  have hq : QuasiMeasurePreserving q ((volume : Measure (Shell n)).prod volume)
      (spectatorRestVolume m n) :=
    ((restAssoc_preserving m n).symm (restAssoc m n)).quasiMeasurePreserving.comp
      (MeasureTheory.QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id _) (occupationCoordinates_cartesian_quasi c ϑ m))
  have hp : Measurable p := (measurable_const_smul _).comp measurable_snd
  have hPV : ∀ᵐ w ∂spectatorRestVolume m n, ∀ j : Spins (2+m),
      Tendsto (fun ε => productExcision ϑ width (fun z => U z j) ε w)
        (𝓝[>] 0) (𝓝 (L j w)) := by
    rw [ae_all_iff]
    intro j
    exact (ae_productExcision ϑ hw (h j)).mono fun _ hw => hw.2
  refine ⟨fun z => radialReconstruct (p z) (fun j => L j (q z)) i,
    measurable_radialReconstruct_with_parameter hp
      (fun j => (Lp.stronglyMeasurable (L j)).measurable.comp hq.measurable) i, ?_⟩
  filter_upwards [hq.ae hPV, quasiMeasurePreserving_snd.ae
    ((quasiMeasurePreserving_smul (volume : Measure (Shell (2+m))) c.quantum.ne').ae
      (ae_shell_massShell c (n := 2+m) (by omega)))] with z hz hms
  exact congrFun (transform_eq_radialReconstruct ϑ width (p := p z) ⟨by omega, hms⟩
    (spectator x v z.1 a) (fun j => L j (q z)) hz).1 i

/-- Jointly almost-everywhere measurability in Cartesian normalization. -/
theorem aemeasurable_spectator_radial_cartesian (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (m n : ℕ) (v : x.H.E) (a : Spins n) (i : Spins (2 + m)) :
    AEMeasurable (fun z : Shell n × Shell (2+m) =>
      cartesian c (Canonical.LogMass.transform ϑ width (spectator x v z.1 a)) z.2 i)
      ((volume : Measure (Shell n)).prod volume) := by
  have hj : Measurable (fun z : Shell n × Shell (2+m) => (jac c (c.hbar • z.2) : ℂ)) := by
    unfold jac
    fun_prop
  exact (aemeasurable_spectator_radial ϑ hw m n v a i).div hj.aemeasurable

/-- Every transformed active spin column lies in joint Cartesian L²
with the same physical norm estimate summed over the active columns. -/
theorem memLp_spectator_radial_cartesian (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (m n : ℕ) (v : x.H.E) (a : Spins n) (i : Spins (2 + m)) :
    MemLp (fun z : Shell n × Shell (2+m) =>
      cartesian c (Canonical.LogMass.transform ϑ width (spectator x v z.1 a)) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume) := by
  let F (a : Spins n) (z : Shell n × Shell (2+m)) (i : Spins (2+m)) :=
    cartesian c (Canonical.LogMass.transform ϑ width (spectator x v z.1 a)) z.2 i
  have hF : AEMeasurable (fun z => F a z i) ((volume : Measure (Shell n)).prod volume) :=
    aemeasurable_spectator_radial_cartesian ϑ hw m n v a i
  apply memLp_two_of_lintegral_sq hF
  calc
    _ = ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m), ENNReal.ofReal (‖F a (k,p) i‖ ^ 2) :=
      lintegral_prod _ (hF.norm.pow_const 2).ennreal_ofReal
    _ ≤ ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m), ENNReal.ofReal (∑ j, ‖F a (k,p) j‖ ^ 2) :=
      lintegral_mono fun k => lintegral_mono fun p => ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j => ‖F a (k,p) j‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
    _ ≤ ∑ a : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖F a (k,p) j‖ ^ 2) :=
      Finset.single_le_sum (f := fun a : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell (2+m),
        ENNReal.ofReal (∑ j, ‖F a (k,p) j‖ ^ 2)) (fun _ _ => bot_le) (Finset.mem_univ a)
    _ ≤ ENNReal.ofReal (occupationRadialBound ϑ ^ 2) *
        ∫⁻ p : Shell ((2+m)+n), ENNReal.ofReal (∑ j, ‖x.F.wave ((2+m)+n) v p j‖ ^ 2) :=
      lintegral_spectator_radial_norm_sq_le ϑ hw m n v
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_full_sector_norm_lt_top (2+m+n) v)

private theorem aemeasurable_spectator (r n : ℕ) (v : x.H.E) (a : Spins n) (i : Spins r) :
    AEMeasurable (fun z : Shell n × Shell r => spectator x v z.1 a (c.hbar • z.2) i)
      ((volume : Measure (Shell n)).prod volume) := by
  have hj : Measurable (fun z : Shell n × Shell r => (jac c (c.hbar • z.2) : ℂ)) := by
    unfold jac
    fun_prop
  have hW := AEMeasurable.comp_quasiMeasurePreserving
    ((x.F.valid (r+n) v).1 (Fin.append i a)).aestronglyMeasurable.aemeasurable
    (append_swap_volume_preserving r n).quasiMeasurePreserving
  change AEMeasurable (fun z : Shell n × Shell r => (jac c (c.hbar • z.2) : ℂ) *
    x.F.wave (r+n) v (Fin.append (c.hbar⁻¹ • (c.hbar • z.2)) z.1) (Fin.append i a)) _
  simp_rw [inv_smul_smul₀ c.quantum.ne']
  exact hj.aemeasurable.mul hW

private theorem aemeasurable_spectator_contraction {r s n : ℕ}
    {μ : Measure (Shell r × Shell s)} [SFinite μ] (hμ : Conservation μ)
    (K : KernelRS r s) (hK : ∀ i j, Measurable (fun z : Shell r × Shell s => K z.1 z.2 i j))
    {F : Shell n → Sector r} {G : Shell n → Sector s}
    (hF : ∀ i, AEMeasurable (fun z : Shell n × Shell r => F z.1 (c.hbar • z.2) i)
      ((volume : Measure (Shell n)).prod volume))
    (hG : ∀ j, AEMeasurable (fun z : Shell n × Shell s => G z.1 (c.hbar • z.2) j)
      ((volume : Measure (Shell n)).prod volume)) :
    AEMeasurable (fun z : Shell n × (Shell r × Shell s) =>
      contraction K (F z.1) (G z.1) z.2) ((volume : Measure (Shell n)).prod μ) := by
  obtain ⟨hl, hr⟩ := ae_shell_projections hμ (local_marginals hμ)
  let hleft := MeasureTheory.QuasiMeasurePreserving.prodMap
    (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
    ((quasiMeasurePreserving_smul (volume : Measure (Shell r)) (inv_ne_zero c.quantum.ne')).comp hl)
  let hright := MeasureTheory.QuasiMeasurePreserving.prodMap
    (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
    ((quasiMeasurePreserving_smul (volume : Measure (Shell s)) (inv_ne_zero c.quantum.ne')).comp hr)
  have hF' (i : Spins r) :
      AEMeasurable (fun z : Shell n × (Shell r × Shell s) => F z.1 z.2.1 i)
        ((volume : Measure (Shell n)).prod μ) := by
    have h := (hF i).comp_quasiMeasurePreserving hleft
    change AEMeasurable (fun z : Shell n × (Shell r × Shell s) =>
      F z.1 (c.hbar • (c.hbar⁻¹ • z.2.1)) i) ((volume : Measure (Shell n)).prod μ) at h
    simpa only [smul_inv_smul₀ c.quantum.ne'] using h
  have hG' (j : Spins s) :
      AEMeasurable (fun z : Shell n × (Shell r × Shell s) => G z.1 z.2.2 j)
        ((volume : Measure (Shell n)).prod μ) := by
    have h := (hG j).comp_quasiMeasurePreserving hright
    change AEMeasurable (fun z : Shell n × (Shell r × Shell s) =>
      G z.1 (c.hbar • (c.hbar⁻¹ • z.2.2)) j) ((volume : Measure (Shell n)).prod μ) at h
    simpa only [smul_inv_smul₀ c.quantum.ne'] using h
  unfold contraction
  apply Finset.aemeasurable_fun_sum
  intro i _
  apply Finset.aemeasurable_fun_sum
  intro j _
  exact (((hG' j).aestronglyMeasurable.star.aemeasurable).mul
    ((hK i j).comp measurable_snd).aemeasurable).mul (hF' i)

/-- For a measurable kernel block, finite joint absolute integrals of the
two mixed contractions supply the canonical section contract on the
conserving measure. The principal values use Cartesian shell volume. -/
theorem activeRadialSections_of_finiteIntegral (p : Packets x) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (m l n : ℕ) (K : KernelRS (2+m) (2+l))
    (hK : ∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (u v : x.H.E)
    (hR : ∀ a : Spins n, HasFiniteIntegral (fun z : Shell n × (Shell (2+m) × Shell (2+l)) =>
      contraction K (spectator x u z.1 a)
        (Canonical.LogMass.transform ϑ width (spectator x v z.1 a)) z.2)
      ((volume : Measure (Shell n)).prod (p.measure (2+m) (2+l))))
    (hL : ∀ a : Spins n, HasFiniteIntegral (fun z : Shell n × (Shell (2+m) × Shell (2+l)) =>
      contraction K (Canonical.LogMass.transform ϑ width (spectator x u z.1 a))
        (spectator x v z.1 a) z.2)
      ((volume : Measure (Shell n)).prod (p.measure (2+m) (2+l)))) :
    Canonical.RadialForms.Sections x (Canonical.RadialForms.active p ϑ width K)
      (Canonical.RadialForms.activeDomain p ϑ width K) n u v := by
  intro a
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  have hRa := aemeasurable_spectator_contraction (c := c) hμ K hK
    (F := fun k => spectator x u k a)
    (G := fun k => Canonical.LogMass.transform ϑ width (spectator x v k a))
    (aemeasurable_spectator (2+m) n u a) (aemeasurable_spectator_radial ϑ hw l n v a)
  have hLa := aemeasurable_spectator_contraction (c := c) hμ K hK
    (F := fun k => Canonical.LogMass.transform ϑ width (spectator x u k a))
    (G := fun k => spectator x v k a)
    (aemeasurable_spectator_radial ϑ hw m n u a) (aemeasurable_spectator (2+l) n v a)
  have hiR := And.intro hRa.aestronglyMeasurable (hR a)
  have hiL := And.intro hLa.aestronglyMeasurable (hL a)
  change Integrable _ _ at hiR hiL
  refine ⟨?_, (hiR.integral_prod_left.sub hiL.integral_prod_left).div_const 4⟩
  filter_upwards [spectator_cartesian_ordered (2+m) n u a, spectator_cartesian_ordered (2+l) n v a,
    spectator_radial_principal ϑ hw m n u a, spectator_radial_principal ϑ hw l n v a,
    hiR.prod_right_ae, hiL.prod_right_ae] with _ hOu hOv hVu hVv hIR hIL
  exact ⟨hOu, hOv, hVu, hVv, hIR, hIL⟩

end QG.Scalar.Scattering
