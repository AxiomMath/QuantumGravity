import QG.Scalar.Fields.Slices.ADMEllipsoidControls
import QG.Scalar.Fields.Slices.ADMTimeReflection
import QG.Scalar.Fields.Slices.ADMSystemEnergy

/-! Exact support for homogeneous-off-source ADM wave balances. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields
open ScalarModel

structure NearFlatADMStrip (g : Metric4) (h : Four → Mat3) (N : Function4) (V : Four → Space3)
    (I : Set ℝ) (L : ℝ) : Prop where
  modulus_nonneg : 0 ≤ L
  metric : ∀ z : Four, z.1 ∈ I → g z = assemble (h z) (N z) (fun j => V z j)
  positive : ∀ z : Four, z.1 ∈ I → (h z).PosDef
  lapse : ∀ z : Four, z.1 ∈ I → 1/2 ≤ N z ∧ N z ≤ 2
  shift : ∀ z : Four, z.1 ∈ I → ‖V z‖ ≤ 1/1000
  spatial : ∀ z : Four, z.1 ∈ I → ∀ u : Space3,
    (‖u‖/2)^2 ≤ admSpatialPair (h z) (fun j => u j) (fun j => u j) ∧
      admSpatialPair (h z) (fun j => u j) (fun j => u j) ≤ (2*‖u‖)^2
  modulus : ∀ p q : Four, p.1 ∈ I → q.1 ∈ I → ∀ s ∈ Icc (1 : ℝ) 2, ∀ u : Space3, ‖u‖ ≤ 9 →
    metricPair (g p) (s,u) (s,u) ≤ metricPair (g q) (s,u) (s,u) + L * dist p q

/-- A nonzero state of a finite ADM wave system has a source in its past in the exact
relation. The bulk estimate controls the sum of the block energies and permits coupling in
the lower-order terms. -/
theorem nearFlatADM_system_retarded_support
    {ι : Type*} [Fintype ι] {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3}
    {U : Four → ι → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} {a b L C : ℝ}
    (hK : IsClosed K) (hJ : Icc a b ⊆ J) (hgeom : NearFlatADMStrip g h N V (Icc a b) L)
    (hU : Continuous U) (hinit : ∀ x, U (a,x) = 0) {p : Four} (hp : p.1 ∈ Icc a b)
    (hpU : U p ≠ 0) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (h p) (N p) (fun j => V p j) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∃ q ∈ K, Reaches g J q p := by
  intro E F hE hF hbulk
  have hap : a < p.1 := by
    refine lt_of_le_of_ne hp.1 fun h => hpU ?_
    change U (p.1,p.2) = 0
    rw [← h]
    exact hinit p.2
  have hcont : Continuous (fun t : ℝ => U (t,p.2)) := hU.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff_ball.mp (hcont.continuousAt.eventually_ne hpU)
  let ρ := min ε (p.1-a) / 2
  have hρ : 0 < ρ := half_pos (lt_min hε (sub_pos.mpr hap))
  have hρε : ρ < ε := (half_lt_self (lt_min hε (sub_pos.mpr hap))).trans_le (min_le_left ..)
  have hρa : ρ < p.1-a :=
    (half_lt_self (lt_min hε (sub_pos.mpr hap))).trans_le (min_le_right ..)
  let t₀ := p.1-ρ
  have hat : a ≤ t₀ := by dsimp [t₀]; linarith
  have htp : t₀ + ρ = p.1 := by dsimp [t₀]; ring
  have hsub : Icc a (t₀+ρ) ⊆ Icc a b := by rw [htp]; exact Icc_subset_Icc le_rfl hp.2
  have hsub₀ : Icc a t₀ ⊆ Icc a (t₀+ρ) := Icc_subset_Icc le_rfl (by linarith)
  have hp₀ : U (t₀,p.2) ≠ 0 := by
    apply hne t₀
    rw [Metric.mem_ball, Real.dist_eq]
    have he : t₀-p.1 = -ρ := by dsimp [t₀]; ring
    rw [he, abs_neg, abs_of_nonneg hρ.le]
    exact hρε
  have hroom (d : ℝ) (hd : d ∈ Icc 0 ρ) : Reaches g J (t₀+d,p.2) p := by
    have hd' : t₀+d ≤ p.1 := by linarith [hd.2]
    have ht : Icc (t₀+d) p.1 ⊆ Icc a b :=
      Icc_subset_Icc (by linarith [hd.1]) hp.2
    change Reaches g J (t₀+d,p.2) (p.1,p.2)
    apply reaches_vertical_of_nonpos hd' (ht.trans hJ)
    intro t htime
    have hT := ht htime
    rw [hgeom.metric (t,p.2) hT]
    exact (nearFlatADM_delay_pairings (hgeom.positive (t,p.2) hT) (hgeom.lapse (t,p.2) hT).1
      (hgeom.shift (t,p.2) hT) (u := 0) (by simp) (fun v => (hgeom.spatial (t,p.2) hT v).2)).2
  have hfamily := nearFlatADM_ellipsoid_family (a := a) (b := t₀) (ρ := ρ)
    hρ.le hgeom.modulus_nonneg (fun z hz => hgeom.metric z (hsub hz))
    (fun z hz => hgeom.positive z (hsub hz)) (fun z hz => hgeom.lapse z (hsub hz))
    (fun z hz => hgeom.shift z (hsub hz)) (fun z hz => hgeom.spatial z (hsub hz))
    (fun p q hp hq => hgeom.modulus p q (hsub hp) (hsub hq))
  exact adm_wave_system_reaches_from_source hK hat hρ (by norm_num : 0 < (1/4 : ℝ)) hgeom.modulus_nonneg
    (hsub.trans hJ) hroom (fun t ht x => hgeom.positive (t,x) (hsub (hsub₀ ht)))
    (fun t ht x => (by linarith [(hgeom.lapse (t,x) (hsub (hsub₀ ht))).1]))
    hinit (subset_tsupport _ hp₀) hfamily hE hF
    (fun t ht => hbulk t (Ico_subset_Ico le_rfl (by linarith [hp.2, htp]) ht))

private theorem NearFlatADMStrip.reflect
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3} {I : Set ℝ} {L : ℝ}
    (hgeom : NearFlatADMStrip g h N V I L) :
    NearFlatADMStrip (reflectADMMetric h N V) (h ∘ reflectADML) (N ∘ reflectADML)
      (fun p => -V (reflectADML p)) ((fun t : ℝ => -t) ⁻¹' I) L := by
  refine ⟨hgeom.modulus_nonneg, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => hgeom.positive (reflectADML p) hp
  · exact fun p hp => hgeom.lapse (reflectADML p) hp
  · intro p hp
    simpa only [norm_neg] using hgeom.shift (reflectADML p) hp
  · exact fun p hp => hgeom.spatial (reflectADML p) hp
  · intro p q hp hq s hs u hu
    have hL := hgeom.modulus (reflectADML p) (reflectADML q) hp hq s hs (-u) (by simpa using hu)
    have hform (z : Four) (hz : z.1 ∈ ((fun t : ℝ => -t) ⁻¹' I)) :
        metricPair (g (reflectADML z)) (s,-u) (s,-u) =
          metricPair (reflectADMMetric h N V z) (s,u) (s,u) := by
      rw [hgeom.metric (reflectADML z) hz]
      simpa only [reflectADMMetric, reflectADML_apply, Prod.neg_mk, neg_neg] using adm_metricPair_time_reversal
        (isHermitian_iff_isSymm.mp (hgeom.positive (reflectADML z) hz).1)
        (N (reflectADML z)) (V (reflectADML z)) (s,u)
    rw [hform p hp, hform q hq] at hL
    have hdist : dist (reflectADML p) (reflectADML q) = dist p q := by
      simp only [reflectADML_apply, Prod.dist_eq, dist_neg_neg]
    rwa [hdist] at hL

private def flipWaveState (U : ADMFirstOrderState) : ADMFirstOrderState := (-U.1,U.2)

private theorem flipWaveState_ne_zero {U : ADMFirstOrderState} (h : U ≠ 0) :
    flipWaveState U ≠ 0 := by
  intro hz
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  exact h (Prod.ext (neg_eq_zero.mp h₁) h₂)

private theorem adm_waveEnergy_flip (h : Mat3) (U : ADMFirstOrderState) :
    admWaveEnergyPair h (flipWaveState U) (flipWaveState U) = admWaveEnergyPair h U U := by
  simp [admWaveEnergyPair, flipWaveState]

private theorem adm_waveFlux_flip (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (U : ADMFirstOrderState) (k : Axis) :
    admWaveFlux h N (-V) (flipWaveState U) k = -admWaveFlux h N V U k := by
  unfold admWaveFlux admWaveEnergyPair admWaveSymbol flipWaveState
  simp only [dotProduct_neg, neg_neg, mul_neg, neg_mul, admSpatialPair,
    mulVec_sub, mulVec_smul, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- A nonzero advanced state of a finite ADM wave system has a source in its future in the
exact relation. The total bulk inequality has the reversed sign and terminal data vanish.
-/
theorem nearFlatADM_system_advanced_support
    {ι : Type*} [Fintype ι] {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3}
    {U : Four → ι → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} {a b L C : ℝ}
    (hK : IsClosed K) (hJ : Icc a b ⊆ J) (hgeom : NearFlatADMStrip g h N V (Icc a b) L)
    (hU : Continuous U) (hend : ∀ x, U (b,x) = 0) {p : Four} (hp : p.1 ∈ Icc a b)
    (hpU : U p ≠ 0) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (h p) (N p) (fun j => V p j) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ioc a b, ∀ x, (t,x) ∉ K →
      -(d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x) ≤ C * E (t,x)) →
    ∃ q ∈ K, Reaches g J p q := by
  intro E F hE hF hbulk
  let R := reflectADML
  let Ur : Four → ι → ADMFirstOrderState := fun z i => flipWaveState (U (R z) i)
  let Er : Function4 := E ∘ R
  let Fr : Axis → Function4 := fun k z => -F k (R z)
  have hJr : Icc (-b) (-a) ⊆ ((fun t : ℝ => -t) ⁻¹' Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgeor := hgeom.reflect
  rw [show ((fun t : ℝ => -t) ⁻¹' Icc a b) = Icc (-b) (-a) by
    ext t
    simp] at hgeor
  have hUr : Continuous Ur := by
    apply continuous_pi
    intro i
    have hi := (continuous_apply i).comp (hU.comp R.continuous)
    exact hi.fst.neg.prodMk hi.snd
  have hinitr (x : Space3) : Ur (-b,x) = 0 := by
    funext i
    simp [Ur, R, flipWaveState, hend]
  have hpr : (R p).1 ∈ Icc (-b) (-a) := by
    exact ⟨by simpa [R] using neg_le_neg hp.2, by simpa [R] using neg_le_neg hp.1⟩
  have hpUr : Ur (R p) ≠ 0 := by
    intro hz
    apply hpU
    funext i
    by_contra hi
    have hflip := flipWaveState_ne_zero hi
    apply hflip
    simpa only [Ur, R, reflectADML_apply, neg_neg, Pi.zero_apply] using congrFun hz i
  have hEr_eq : (fun z => admWaveSystemEnergy ((h ∘ R) z) (Ur z)) = Er := by
    funext z
    simp only [admWaveSystemEnergy, Function.comp_apply, Ur, Er, E, adm_waveEnergy_flip]
  have hFr_eq (k : Axis) :
      (fun z => admWaveSystemFlux ((h ∘ R) z) ((N ∘ R) z) (fun j => (-V (R z)) j) (Ur z) k) = Fr k := by
    funext z
    change (∑ i, admWaveFlux (h (R z)) (N (R z)) (-(fun j => V (R z) j))
      (flipWaveState (U (R z) i)) k) = -∑ i, admWaveFlux (h (R z)) (N (R z))
      (fun j => V (R z) j) (U (R z) i) k
    simp only [adm_waveFlux_flip, Finset.sum_neg_distrib]
  have hEr : ContDiff ℝ 1 Er := hE.comp R.contDiff
  have hFr (k : Axis) : ContDiff ℝ 1 (Fr k) := ((hF k).comp R.contDiff).neg
  have hbulkR (t : ℝ) (ht : t ∈ Ico (-b) (-a)) (x : Space3) (hx : (t,x) ∉ R ⁻¹' K) :
      d4 Er 0 (t,x) + ∑ k, partialD (fun z => Fr k (t,z)) k x ≤ C * Er (t,x) := by
    have hdt : d4 Er 0 (t,x) = -(d4 E 0 (-t,x)) := by
      have hf := ((hE.differentiable one_ne_zero (R (t,x))).hasFDerivAt).comp (t,x) R.hasFDerivAt
      change fderiv ℝ Er (t,x) (unit4 0) = -(fderiv ℝ E (-t,x) (unit4 0))
      rw [hf.fderiv]
      change fderiv ℝ E (-t,x) (R (unit4 0)) = _
      rw [show R (unit4 0) = -unit4 0 by simp [R, unit4], map_neg]
    have hdx (k : Axis) : partialD (fun z => Fr k (t,z)) k x =
        -(partialD (fun z => F k (-t,z)) k x) := by
      change fderiv ℝ (fun z => -F k (-t,z)) x (axis k) =
        -(fderiv ℝ (fun z => F k (-t,z)) x (axis k))
      rw [fderiv_fun_neg]
      rfl
    rw [hdt, (by
      apply Finset.sum_congr rfl
      intro i _
      exact hdx i : (∑ k, partialD (fun z => Fr k (t,z)) k x) =
        ∑ k, -(partialD (fun z => F k (-t,z)) k x)), Finset.sum_neg_distrib, ← neg_add]
    exact hbulk (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx
  have hsupport := nearFlatADM_system_retarded_support (C := C) (IsClosed.preimage R.continuous hK)
    hJr hgeor hUr hinitr hpr hpUr
  let EG (z : Four) := admWaveSystemEnergy ((h ∘ R) z) (Ur z)
  let FG (k : Axis) (z : Four) :=
    admWaveSystemFlux ((h ∘ R) z) ((N ∘ R) z) (fun j => (-V (R z)) j) (Ur z) k
  change ContDiff ℝ 1 EG → (∀ k, ContDiff ℝ 1 (FG k)) →
    (∀ t ∈ Ico (-b) (-a), ∀ x, (t,x) ∉ R ⁻¹' K →
      d4 EG 0 (t,x) + ∑ k, partialD (fun z => FG k (t,z)) k x ≤ C * EG (t,x)) →
    ∃ q ∈ R ⁻¹' K,
      Reaches (reflectADMMetric h N V) ((fun t : ℝ => -t) ⁻¹' Icc a b) q (R p) at hsupport
  have hEG : EG = Er := hEr_eq
  have hFG : FG = Fr := funext hFr_eq
  rw [hEG, hFG] at hsupport
  obtain ⟨q, hqK, hpq⟩ := hsupport hEr hFr hbulkR
  refine ⟨R q, hqK, ?_⟩
  have hreach : Reaches g (Icc a b) p (R q) := by
    simpa [R] using reaches_of_reflected_ADM hgeom.metric
      (fun z hz => isHermitian_iff_isSymm.mp (hgeom.positive z hz).1) hpq
  refine Relation.ReflTransGen.mono (r := causalPiece g (Icc a b)) (p := causalPiece g J)
    ?_ p (R q) hreach
  intro x y he
  obtain ⟨f, hf0, hf1, hf, hfC⟩ := he
  exact ⟨f, hf0, hf1, hf, fun t ht => ⟨hJ (hfC t ht).1, (hfC t ht).2⟩⟩

/-- The signed strip support for a coupled ADM wave system whose off-source
balance is a sum of uniformly bounded block-pair terms. -/
theorem nearFlatADM_system_support_of_coupling
    {ι : Type*} [Fintype ι] {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3}
    {U : Four → ι → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} {a b L B : ℝ}
    (retarded : Bool) (hK : IsClosed K) (hJ : Icc a b ⊆ J)
    (hgeom : NearFlatADMStrip g h N V (Icc a b) L) (hU : Continuous U)
    (hzero : ∀ x, U (if retarded then a else b,x) = 0) {p : Four}
    (hp : p.1 ∈ Icc a b) (hpU : U p ≠ 0) (Q : Four → ι → ι → ℝ) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (h p) (N p) (fun j => V p j) (U p) k
    let T := if retarded then Ico a b else Ioc a b
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ T, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x = ∑ i, ∑ j, Q (t,x) i j) →
    (∀ t ∈ T, ∀ x, (t,x) ∉ K → ∀ i j,
      |Q (t,x) i j| ≤ B / 2 * (admWaveEnergyPair (h (t,x)) (U (t,x) i) (U (t,x) i) +
        admWaveEnergyPair (h (t,x)) (U (t,x) j) (U (t,x) j))) →
    ∃ q ∈ K, if retarded then Reaches g J q p else Reaches g J p q := by
  intro E F T hE hF hbalance hbound
  have hbulk (t : ℝ) (ht : t ∈ T) (x : Space3) (hx : (t,x) ∉ K) :
      |d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x| ≤
        (B * Fintype.card ι) * E (t,x) := by
    rw [hbalance t ht x hx]
    exact admWaveSystemEnergy_abs_coupling_le _ _ _ _ (hbound t ht x hx)
  cases retarded
  · exact nearFlatADM_system_advanced_support hK hJ hgeom hU hzero hp hpU hE hF
      (fun t ht x hx => (neg_le_abs _).trans (hbulk t ht x hx))
  · exact nearFlatADM_system_retarded_support hK hJ hgeom hU hzero hp hpU hE hF
      (fun t ht x hx => (le_abs_self _).trans (hbulk t ht x hx))

/-- The single wave block instance of retarded strip support. -/
theorem nearFlatADM_retarded_support
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3}
    {U : Four → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} {a b L C : ℝ}
    (hK : IsClosed K) (hJ : Icc a b ⊆ J) (hgeom : NearFlatADMStrip g h N V (Icc a b) L)
    (hU : Continuous U) (hinit : ∀ x, U (a,x) = 0) {p : Four} (hp : p.1 ∈ Icc a b)
    (hpU : U p ≠ 0) :
    let E : Function4 := fun p => admWaveEnergyPair (h p) (U p) (U p)
    let F : Axis → Function4 := fun k p => admWaveFlux (h p) (N p) (fun j => V p j) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, (t,x) ∉ K →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∃ q ∈ K, Reaches g J q p := by
  intro E F hE hF hbulk
  let U' (p : Four) (_ : Unit) := U p
  have hU' : Continuous U' := continuous_pi (fun _ => hU)
  have hpU' : U' p ≠ 0 := fun h => hpU (congrFun h ())
  have h := nearFlatADM_system_retarded_support (C := C) hK hJ hgeom hU'
    (fun x => funext fun i => hinit x) hp hpU'
  simp only [admWaveSystemEnergy, admWaveSystemFlux, Fintype.sum_unique, U'] at h
  exact h hE hF hbulk

/-- The single wave block instance of advanced strip support. -/
theorem nearFlatADM_advanced_support
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3}
    {U : Four → ADMFirstOrderState} {K : Set Four} {J : Set ℝ} {a b L C : ℝ}
    (hK : IsClosed K) (hJ : Icc a b ⊆ J) (hgeom : NearFlatADMStrip g h N V (Icc a b) L)
    (hU : Continuous U) (hend : ∀ x, U (b,x) = 0) {p : Four} (hp : p.1 ∈ Icc a b)
    (hpU : U p ≠ 0) :
    let E : Function4 := fun p => admWaveEnergyPair (h p) (U p) (U p)
    let F : Axis → Function4 := fun k p => admWaveFlux (h p) (N p) (fun j => V p j) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ioc a b, ∀ x, (t,x) ∉ K →
      -(d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x) ≤ C * E (t,x)) →
    ∃ q ∈ K, Reaches g J p q := by
  intro E F hE hF hbulk
  let U' (p : Four) (_ : Unit) := U p
  have hU' : Continuous U' := continuous_pi (fun _ => hU)
  have hpU' : U' p ≠ 0 := fun h => hpU (congrFun h ())
  have h := nearFlatADM_system_advanced_support (C := C) hK hJ hgeom hU'
    (fun x => funext fun i => hend x) hp hpU'
  simp only [admWaveSystemEnergy, admWaveSystemFlux, Fintype.sum_unique, U'] at h
  exact h hE hF hbulk

end QG.Scalar.Fields
