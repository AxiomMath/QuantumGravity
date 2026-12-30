import QG.Scalar.Fields.Slices.WaitCompactGreen
import QG.Scalar.Fields.Slices.ADMReducedOverlap
import QG.Scalar.Fields.Reconstruction.CausalStripRestriction
import QG.Scalar.Fields.Slices.ADMWaitModulus
import QG.Scalar.Fields.Slices.GreenSupport

/-! The retarded and advanced Green solutions on the actual open wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry (EinsteinFlow)

/-- A spacetime variation vanishes as a germ outside a spatial ball on
each closed interior slab of the wait. The radius may depend on the slab. -/
def WaitSpatialCarrier (d : History) (i : ℕ) (v : Source) : Prop :=
  ∀ {a b : ℝ}, Icc a b ⊆ interior d i →
    ∃ R : ℝ, ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ →
      (v.1 =ᶠ[𝓝 p] 0) ∧ (v.2 =ᶠ[𝓝 p] 0)

/-- Both signed Green solutions are constructed from the same complete source,
on the same regular Einstein–scalar wait and in the certified reach relation. -/
theorem wait_exists_compactlyCarriedGreen {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (hgeom : ∀ {a b : ℝ}, Icc a b ⊆ interior d i →
      ∃ L, NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
        (waitLapse e d i) (waitShift e d i) (Icc a b) L)
    (J : Source) (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) (forward : Bool) :
    ∃ v, Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v forward ∧
      WaitSpatialCarrier d i v := by
  classical
  by_cases hI : (interior d i).Nonempty
  swap
  · exact ⟨0, ⟨fun n => ⟨contDiffOn_const, contDiffOn_const⟩, fun p hp => (hI ⟨p.1,hp⟩).elim⟩,
      fun {a b} hsub => ⟨0, fun p hp _ => (hI ⟨p.1,hsub hp⟩).elim⟩⟩
  obtain ⟨E⟩ := exists_waitSlabExhaustion_of_completeSource hI hJ
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let S := interior d i ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  obtain ⟨R₀, hR₀⟩ := ((completeSource_locus_compact hJ).image continuous_snd.norm).bddAbove
  have hn (n : ℕ) : E.lo n < E.hi n := (E.lo_before n).trans (E.ordered.trans (E.after_hi n))
  have hNested {n k : ℕ} (hnk : n ≤ k) : Icc (E.lo n) (E.hi n) ⊆ Icc (E.lo k) (E.hi k) := by
    rw [← closure_Ioo (hn n).ne, ← closure_Ioo (hn k).ne]
    exact closure_mono (E.nested hnk)
  choose m ψ R hm hψ hsymm hzero hout heq hgauge hEuler hReach using fun n : ℕ =>
    wait_exists_compactGreen_on_slab e hd hi @hgeom J hJ (R₀ := R₀) (E.lo_before n) E.ordered (E.after_hi n)
      (E.inside n) E.source_dates (fun p hp => hR₀ ⟨p,hp,rfl⟩) forward
  have hAgree (n k : ℕ) (hnk : n ≤ k) (p : Four) (hp : p.1 ∈ Ioo (E.lo n) (E.hi n)) :
      (m n p, ψ n p) = (m k p, ψ k p) := by
    let a := if forward then E.before else E.lo n
    let b := if forward then E.hi n else E.after
    have hsub : Icc a b ⊆ Icc (E.lo n) (E.hi n) := by
      cases forward
      · exact Icc_subset_Icc le_rfl (E.after_hi n).le
      · exact Icc_subset_Icc (E.lo_before n).le le_rfl
    by_cases hpab : p.1 ∈ Icc a b
    swap
    · have hside : p.1 ∈ if forward then Iic E.before else Ici E.after := by
        cases forward
        · exact le_of_lt (lt_of_not_ge (fun h => hpab ⟨hp.1.le,h⟩))
        · exact le_of_lt (lt_of_not_ge (fun h => hpab ⟨h,hp.2.le⟩))
      have hdate := E.inside n (Ioo_subset_Icc_self hp)
      exact (hzero n p.1 hside p.2 hdate).trans (hzero k p.1 hside p.2 hdate).symm
    let H := Icc a b ×ˢ Metric.closedBall (0 : Space3) (max (R n) (R k))
    have hH : IsCompact H := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hHI : H ⊆ S := fun q hq => ⟨E.inside n (hsub hq.1),mem_univ _⟩
    have hnearFlat (q : Four) (hq : q ∈ S) :
        ∃ L, NearFlatADMStrip g (waitSpatialMetric e d i) (waitLapse e d i)
          (waitShift e d i) (Icc q.1 q.1) L :=
      hgeom (by simpa only [Icc_self, singleton_subset_iff] using hq.1)
    obtain ⟨A,_,hA⟩ := exists_admCompactExtension_speedBound hS hH hHI
      (wait_inverseSpatial_smooth e hd hi) (waitWaveCoefficient_smooth e hd hi .lapse)
      (fun j => waitWaveCoefficient_smooth e hd hi (.shift j))
      (fun q hq => (hnearFlat q hq).choose_spec.positive q ⟨le_rfl,le_rfl⟩)
      (fun q hq => (hnearFlat q hq).choose_spec.lapse q ⟨le_rfl,le_rfl⟩)
      (fun q hq => (hnearFlat q hq).choose_spec.shift q ⟨le_rfl,le_rfl⟩)
      (fun q hq u => ((hnearFlat q hq).choose_spec.spatial q ⟨le_rfl,le_rfl⟩ u).1)
    obtain ⟨φ',hφ',hφ'K,_,hφ'near⟩ :=
      exists_admCompactScalarSource hS hH hHI (waitWaveCoefficient_smooth e hd hi .scalar)
    have haI : a ∈ interior d i := E.inside n (hsub ⟨le_rfl,hpab.1.trans hpab.2⟩)
    have hbI : b ∈ interior d i := E.inside n (hsub ⟨hpab.1.trans hpab.2,le_rfl⟩)
    obtain ⟨l',hl₀,hl₁⟩ := exists_between haI.1
    obtain ⟨t',ht₀,ht₁⟩ := exists_between hbI.2
    have hSt : Ioo l' t' ×ˢ (univ : Set Space3) ⊆ S := fun q hq =>
      ⟨⟨hl₀.trans hq.1.1,hq.1.2.trans ht₁⟩,mem_univ _⟩
    have hc (j : ℕ) (u : ℝ) (hu : u ∈ if forward then Icc l' a else Icc b t') (r : Space3) :
        (m j (u,r), ψ j (u,r)) = 0 := by
      cases forward
      · exact hzero j u hu.1 r ⟨haI.1.trans_le ((hpab.1.trans hpab.2).trans hu.1),hu.2.trans_lt ht₁⟩
      · exact hzero j u hu.2 r ⟨hl₀.trans_le hu.1,(hu.2.trans (hpab.1.trans hpab.2)).trans_lt hbI.2⟩
    have hJss (q : Four) (hq : q ∈ H) : (reducedWaitRicciSource c g J q).IsSymm := by
      rw [reducedWaitRicciSource_eq]
      exact (reducedWaitMetricForce_symm c g J q
        ((actualWait_metric_regularity (e := e) hd hi).2.2 q (hHI hq).1).1 (hJ.1.2.2 q)).smul _
    refine A.wait_reducedEinsteinScalar_eq_of_zeroCollar e hd hi hHI forward hl₁ ht₀
      (by norm_num : (0:ℝ) < 5) hA hφ' hφ'K hφ'near hJss
      (fun j k => (hm n j k).mono hSt) (fun j l => (hm k j l).mono hSt)
      ((hψ n).mono hSt) ((hψ k).mono hSt)
      (fun q _ => hsymm n q) (fun q _ => hsymm k q)
      (fun q hq _ => heq n q (hsub hq)) (fun q hq _ => heq k q (hNested hnk (hsub hq)))
      (hc n) (hc k) ?_ hpab
    intro q hq hqH
    have hfar : max (R n) (R k) < ‖q.2‖ := by
      by_contra! hfar
      exact hqH ⟨hq, by simpa [Metric.mem_closedBall,dist_zero_right] using hfar⟩
    have h₁ := hout n q (hsub hq) ((le_max_left _ _).trans_lt hfar)
    have h₂ := hout k q (hNested hnk (hsub hq)) ((le_max_right _ _).trans_lt hfar)
    exact ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  have hSupport (n : ℕ) (p : Four) (hp : p.1 ∈ Ioo (E.lo n) (E.hi n))
      (hv : (m n p,ψ n p) ≠ 0) :
      ∃ q ∈ locus J, if forward then Reaches g (Icc (E.lo n) (E.hi n)) q p
        else Reaches g (Icc (E.lo n) (E.hi n)) p q := by
    obtain ⟨q,hq,hr⟩ := hReach n p (Ioo_subset_Icc_self hp) hv
    have hh := E.source_dates ⟨q,hq,rfl⟩
    have hq' : q.1 ∈ Icc (E.lo n) (E.hi n) :=
      ⟨(E.lo_before n).le.trans hh.1.le,hh.2.le.trans (E.after_hi n).le⟩
    exact ⟨q,hq,by cases forward <;> first
      | exact reaches_Icc_of_endpoints hr hq' (Ioo_subset_Icc_self hp)
      | exact reaches_Icc_of_endpoints hr (Ioo_subset_Icc_self hp) hq'⟩
  obtain ⟨M,Ψ,hMs,hΨs,hSym,hLocal,_,hSol⟩ := E.glue forward c.gamma g φ
    (reducedWaitRicciSource c g J) J.2 m ψ
    (fun n j k => (hm n j k).mono (prod_mono (Ioo_subset_Icc_self.trans (E.inside n)) subset_rfl))
    (fun n => (hψ n).mono (prod_mono (Ioo_subset_Icc_self.trans (E.inside n)) subset_rfl))
    (fun n p _ => hsymm n p)
    (fun n t ht hside r => hzero n t hside r (E.inside n (Ioo_subset_Icc_self ht)))
    (fun n p hp => heq n p (Ioo_subset_Icc_self hp)) hSupport hAgree
  refine ⟨(M,Ψ),⟨fun n => ⟨hMs.of_le (by simp),hΨs.of_le (by simp)⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨n,hn'⟩ := E.cofinal p.1 hp
    have hN : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ Ioo (E.lo n) (E.hi n) :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hn'
    have hLM : M =ᶠ[𝓝 p] m n := hN.mono fun q hq => congrArg Prod.fst (hLocal n q hq)
    have hLΨ : Ψ =ᶠ[𝓝 p] ψ n := hN.mono fun q hq => congrArg Prod.snd (hLocal n q hq)
    have hGauge : loweredWaveGauge c.gamma g M φ Ψ =ᶠ[𝓝 p] 0 := by
      filter_upwards [hLM.eventually_nhds,hLΨ.eventually_nhds,hN] with q hM hΨ hq
      exact (loweredWaveGauge_congr_variation hM hΨ).trans (hgauge n q (Ioo_subset_Icc_self hq))
    have hSet : (Prod.fst ⁻¹' interior d i : Set Four) ∈ 𝓝 p :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hp
    refine ⟨hSym p, wait_hasDerivAt_fieldEq_of_reduced_zero_gauge e hd hi hp ?_ ?_ hGauge (hSol p hp).1,
      (hSol p hp).2⟩
    · intro j k
      exact (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp
        ((hMs.contDiffAt hSet).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))) j k
    · exact (hΨs.contDiffAt hSet).of_le (by simp)

  · intro a b hsub
    by_cases hab : a ≤ b
    · obtain ⟨n,hn⟩ := E.cofinal a (hsub ⟨le_rfl,hab⟩)
      obtain ⟨k,hk⟩ := E.cofinal b (hsub ⟨hab,le_rfl⟩)
      let l := max n k
      have ha := E.nested (show n ≤ l from le_max_left n k) hn
      have hb := E.nested (show k ≤ l from le_max_right n k) hk
      refine ⟨R l, fun p hp hR => ?_⟩
      have ht : p.1 ∈ Ioo (E.lo l) (E.hi l) :=
        ⟨ha.1.trans_le hp.1,hp.2.trans_lt hb.2⟩
      have hN : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ Ioo (E.lo l) (E.hi l) :=
        (isOpen_Ioo.preimage continuous_fst).mem_nhds ht
      obtain ⟨hM,hΨ⟩ := hout l p (Ioo_subset_Icc_self ht) hR
      have hLM : M =ᶠ[𝓝 p] m l := hN.mono fun q hq => congrArg Prod.fst (hLocal l q hq)
      have hLΨ : Ψ =ᶠ[𝓝 p] ψ l := hN.mono fun q hq => congrArg Prod.snd (hLocal l q hq)
      exact ⟨hLM.trans hM, hLΨ.trans hΨ⟩
    · exact ⟨0, fun p hp _ => (hab (hp.1.trans hp.2)).elim⟩

/-- The certified Green predicate for either signed orientation. -/
theorem wait_exists_Green {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (hgeom : ∀ {a b : ℝ}, Icc a b ⊆ interior d i →
      ∃ L, NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
        (waitLapse e d i) (waitShift e d i) (Icc a b) L)
    (J : Source) (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) (forward : Bool) :
    ∃ v, Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v forward := by
  obtain ⟨v,hv,_⟩ := wait_exists_compactlyCarriedGreen e hd hi @hgeom J hJ forward
  exact ⟨v,hv⟩

/-- A single entrance radius supplies advanced and retarded Green solutions for every
complete source on every matched regular wait. -/
theorem EinsteinFlow.wait_Green_solutions {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0 : ℝ), r ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ r → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∀ J, CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J →
          ∃ r a, Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true ∧
            Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false := by
  obtain ⟨ρ,hρ,hsize,hgeom⟩ := QG.Scalar.Fields.EinsteinFlow.waitMetric_nearFlatADM F
  refine ⟨ρ,hρ,hsize,?_⟩
  intro x e hflow hlift hre htime d i hd hi J hJ
  obtain ⟨r,hr⟩ := wait_exists_Green e hd hi (hgeom e hflow hlift hre htime hd hi) J hJ true
  obtain ⟨a,ha⟩ := wait_exists_Green e hd hi (hgeom e hflow hlift hre htime hd hi) J hJ false
  exact ⟨r,a,hr,ha⟩

/-- The Green solutions on the common matched radius give zero Peierls
pairing for every complete test source separated in the certified relation. -/
theorem EinsteinFlow.wait_Green_causal_support {c : Constants} (F : EinsteinFlow c) :
    ∃ ρ > (0 : ℝ), ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let I := interior d i
        ∀ K, CompleteSource g φ I K →
          ∃ r a, Green c g φ I K r true ∧ Green c g φ I K a false ∧
            ∀ J, CompleteSource g φ I J →
              (∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
              sourcePair g J (r - a) = 0 := by
  obtain ⟨ρ, hρ, hsize, hGreen⟩ := EinsteinFlow.wait_Green_solutions F
  refine ⟨ρ, hρ, hsize, ?_⟩
  intro x e hflow hlift hsmall htime d i hd hi g φ I K hK
  obtain ⟨r, a, hr, ha⟩ := hGreen e hflow hlift hsmall htime hd hi K hK
  exact ⟨r, a, hr, ha, fun _ hJ hsep => green_sourcePair_sub_eq_zero hJ hr ha hsep⟩

end QG.Scalar.Fields
