import QG.Scalar.Laboratory.Dials.DialPacketAllocation
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Recognition.Additivity

/-! Annular finite-number packets in the physical zero-clock carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open QG.Scalar.Microscopic
open private annular_zero annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private visitRemainderSubmodule ampLp_portSum from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} (x : Realized c)

private theorem dial_wave_count_iff (v : x.H.E) (N : ℕ) :
    x.F.number.P (Iic (N : ℝ)) v = v ↔
      ∀ m, N < m → x.F.wave m v =ᵐ[volume] 0 := by
  constructor
  · intro h m hm
    have hm' : ¬ (m : ℝ) ≤ N := by exact_mod_cast hm.not_ge
    filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic m v] with k hk
    change x.F.wave m v k = 0
    simpa only [h, mem_Iic, ite_eq_right hm'] using hk
  · intro h
    apply (visitSectors x).ext
    intro m
    change x.F.wave m (x.F.number.P (Iic (N : ℝ)) v) =ᵐ[volume] x.F.wave m v
    by_cases hm : m ≤ N
    · have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
      filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic m v] with k hk
      simpa only [mem_Iic, ite_eq_left hm'] using hk
    · have hm' : ¬ (m : ℝ) ≤ N := by exact_mod_cast hm
      filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic m v,
        h m (Nat.lt_of_not_ge hm)] with k hk hz
      exact (by simpa only [mem_Iic, ite_eq_right hm'] using hk :
        x.F.wave m (x.F.number.P (Iic (N : ℝ)) v) k = 0).trans hz.symm

private def dialFinitePackets : Submodule ℂ x.H.E where
  carrier := {v | finitePacket x v}
  zero_mem' := by
    refine ⟨0, map_zero _, fun m => ⟨0, Fields.wave_zero (visitSectors x) m, ?_, ?_, ?_⟩⟩
    · intro i k
      exact contDiff_const
    · exact HasCompactSupport.zero
    · simp
  add_mem' := by
    rintro u v ⟨Nu, hu, hU⟩ ⟨Nv, hv, hV⟩
    refine ⟨max Nu Nv, (dial_wave_count_iff x _ _).2 fun m hm => ?_, ?_⟩
    · have hmu := (dial_wave_count_iff x _ _).1 hu m ((le_max_left _ _).trans_lt hm)
      have hmv := (dial_wave_count_iff x _ _).1 hv m ((le_max_right _ _).trans_lt hm)
      have hAdd := (visitSectors x).wave_add m u v
      change x.F.wave m (u+v) =ᵐ[volume] x.F.wave m u + x.F.wave m v at hAdd
      exact hAdd.trans (by simpa using hmu.add hmv)
    · intro m
      obtain ⟨f, hf, hfs, hfc, hfa⟩ := hU m
      obtain ⟨g, hg, hgs, hgc, hga⟩ := hV m
      refine ⟨f + g, ((visitSectors x).wave_add m u v).trans (hf.add hg),
        fun i k => (hfs i k).add (hgs i k), hfc.add hgc, ?_⟩
      intro p hp i
      exact (tsupport_add f g hp).elim (fun h => hfa p h i) (fun h => hga p h i)
  smul_mem' := by
    rintro z u ⟨N, hu, hU⟩
    refine ⟨N, by rw [map_smul, hu], ?_⟩
    intro m
    obtain ⟨f, hf, hfs, hfc, hfa⟩ := hU m
    refine ⟨z • f, ((visitSectors x).wave_smul m z u).trans (hf.const_smul z),
      fun i k => ?_, hfc.smul_left, ?_⟩
    · change ContDiff ℝ k (fun p => z * f p i)
      exact contDiff_const.mul (hfs i k)
    · intro p hp i
      exact hfa p (tsupport_smul_subset_right (fun _ : Shell m => z) f hp) i

/-- A coherent vector truncated by the actual total number projection. -/
def dialTruncatedCoherent (N : ℕ) (f : Amp) : x.H.E :=
  x.F.number.P (Iic (N : ℝ)) ((visitSectors x).expVec f)

theorem dialTruncatedCoherent_wave (N n : ℕ) {f : Amp} (hf : Amplitude f) :
    x.F.wave n (dialTruncatedCoherent x N f) =ᵐ[volume]
      if n ≤ N then exponentialSector f n else 0 := by
  have he := (visitSectors x).exponential hf n
  filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n ((visitSectors x).expVec f),
    he] with k hk hf
  change x.F.wave n ((visitSectors x).expVec f) k = exponentialSector f n k at hf
  unfold dialTruncatedCoherent
  rw [hk, mem_Iic, Nat.cast_le, hf]
  split_ifs <;> rfl

private theorem dialExponential_packet {f : Amp} (hf : Annular f) (n : ℕ) :
    (∀ a (m : ℕ), ContDiff ℝ m (fun k => exponentialSector f n k a)) ∧
      HasCompactSupport (exponentialSector f n) ∧
      ∀ k ∈ tsupport (exponentialSector f n), ∀ i, 0 < ‖k i‖ := by
  refine ⟨?_, ?_⟩
  · intro a m
    unfold exponentialSector
    exact (contDiff_prod fun i _ => (hf.2.1 _ m).comp
      ((ContinuousLinearMap.proj i : Shell n →L[ℝ] Space3).contDiff)).div_const _
  obtain ⟨lo, hi, hlo, _, hfSupp⟩ := hf.2.2
  let E := {p : Space3 | ‖p‖ ∈ Icc lo hi}
  have hE : IsCompact E := by
    change IsCompact (norm ⁻¹' Icc lo hi)
    apply (isCompact_closedBall (0 : Space3) hi).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
    intro p hp
    exact mem_closedBall_zero_iff.mpr hp.2
  have hSupport : tsupport (exponentialSector f n) ⊆ univ.pi (fun _ => E) := by
    apply closure_minimal _ (isClosed_set_pi fun _ _ => hE.isClosed)
    intro k hk
    apply mem_univ_pi.mpr
    intro i
    by_contra hi
    apply hk
    funext a
    have hzero : (∏ j, f (k j) (a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (congrFun (hfSupp (k i) hi) (a i))
    simp [exponentialSector, hzero]
  refine ⟨?_, fun k hk i => hlo.trans_le ((mem_univ_pi.mp (hSupport hk) i).1)⟩
  exact (isCompact_univ_pi fun _ => hE).of_isClosed_subset (isClosed_tsupport _) hSupport

theorem dialTruncatedCoherent_packet (N : ℕ) {f : Amp} (hf : Annular f) :
    finitePacket x (dialTruncatedCoherent x N f) := by
  refine ⟨N, (dial_wave_count_iff x _ _).2 fun n hn => ?_, ?_⟩
  · simpa only [ite_eq_right hn.not_ge] using dialTruncatedCoherent_wave x N n hf.1
  · intro n
    by_cases hn : n ≤ N
    · refine ⟨exponentialSector f n, ?_, dialExponential_packet hf n⟩
      simpa only [ite_eq_left hn] using dialTruncatedCoherent_wave x N n hf.1
    · refine ⟨0, ?_, fun _ _ => contDiff_const, HasCompactSupport.zero, by simp⟩
      simpa only [ite_eq_right hn] using dialTruncatedCoherent_wave x N n hf.1

private theorem dial_count_tendsto (v : x.H.E) :
    Tendsto (fun N : ℕ => x.F.number.P (Iic (N : ℝ)) v) atTop (𝓝 v) := by
  let S := x.F.number
  let := S.finite v
  have hmeasure := (tendsto_measure_Iic_atTop (S.law v)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hreal : Tendsto (fun N : ℕ => (S.law v).real (Iic (N : ℝ))) atTop
      (𝓝 ((S.law v).real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (S.law v) univ)).comp hmeasure
  have hnorm : Tendsto (fun N : ℕ => ‖S.P (Iic (N : ℝ)) v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    simpa only [S.mass _ _ measurableSet_Iic, S.mass _ _ MeasurableSet.univ, S.unit,
      one_apply_eq_self] using hreal
  have hdist (N : ℕ) : dist (S.P (Iic (N : ℝ)) v) v =
      Real.sqrt (‖v‖ ^ 2 - ‖S.P (Iic (N : ℝ)) v‖ ^ 2) := by
    have h := (Recognition.fromSpectral S).toEvents.nested
      (measurableSet_Iic (a := (N : ℝ))) MeasurableSet.univ (subset_univ _) v
    change dist (S.P (Iic (N : ℝ)) v) (S.P univ v) =
      Real.sqrt (‖S.P univ v‖ ^ 2 - ‖S.P (Iic (N : ℝ)) v‖ ^ 2) at h
    rwa [S.unit, one_apply_eq_self] at h
  change Tendsto (fun N : ℕ => S.P (Iic (N : ℝ)) v) atTop (𝓝 v)
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hdist]
  simpa only [sub_self, Real.sqrt_zero] using
    ((tendsto_const_nhds (x := ‖v‖ ^ (2 : ℕ))).sub hnorm).sqrt

variable {ι : Type} (e : ι → Amp)

private theorem dialTruncatedCoherent_mem (N : ℕ) (f : RemainderAmplitude e) :
    dialTruncatedCoherent x N f.val.val ∈ dialOrthogonalCoherentSpan (visitSectors x) e := by
  let S := visitSectors x
  let Z := Submodule.span ℂ (Set.range (fun f : RemainderAmplitude e => S.expVec f.val.val))
  change dialTruncatedCoherent x N f.val.val ∈ Z.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).2
  intro v hv
  have hCoeff (n : ℕ) : sectorInner (exponentialSector f.val.val n) (S.wave n v) = 0 := by
    rw [exponential_factor, sector_smul_left, S.sector_coeff_zero v f.val.property (fun z => ?_) n,
      mul_zero]
    let fz : RemainderAmplitude e :=
      ⟨⟨z • f.val.val, amplitude_smul z f.val.property⟩, fun i => by
        rw [pair_smul_right, f.property, mul_zero]⟩
    exact (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span (Set.mem_range_self fz))
  have h := (S.inner (dialTruncatedCoherent x N f.val.val) v).unique
    (hasSum_zero.congr_fun (fun n => ?_))
  · exact h
  · change sectorInner (x.F.wave n (dialTruncatedCoherent x N f.val.val)) (S.wave n v) = 0
    rw [sectorInner_congr (dialTruncatedCoherent_wave x N n f.val.property) EventuallyEq.rfl]
    split_ifs
    · exact hCoeff n
    · simp [sectorInner]

section FiniteModes

variable [Fintype ι]

private theorem dial_project_annular_approx (he : ∀ i, Annular (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (f : RemainderAmplitude e) :
    ∃ g : ℕ → RemainderAmplitude e, (∀ n, Annular (g n).val.val) ∧
      Tendsto (fun n => ampLp (g n).val.val) atTop (𝓝 (ampLp f.val.val)) := by
  have hApprox (j : ℕ) := Fields.annular_approx_amp f.val.property
    (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  choose g hg hdist using hApprox
  have hLim : Tendsto (fun j => ampLp (g j)) atTop (𝓝 (ampLp f.val.val)) := by
    apply (ampLp_tendsto (fun j => (hg j).1) f.val.property).mpr
    apply squeeze_zero (fun j => ?_) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [← ampLp_norm (amplitude_sub (hg j).1 f.val.property)]
      exact norm_nonneg _
    · rw [← ampLp_norm (amplitude_sub (hg j).1 f.val.property), ampLp_sub (hg j).1 f.val.property,
        norm_sub_rev, ← ampLp_sub f.val.property (hg j).1, ampLp_norm (amplitude_sub f.val.property (hg j).1)]
      exact (hdist j).le
  let z (j : ℕ) (i : ι) := -pairAmp (e i) (g j)
  let g' (j : ℕ) := g j + ∑ i, z j i • e i
  have hsum (j : ℕ) : ∑ i, z j i • e i = portSum e (Finsupp.equivFunOnFinite.symm (z j)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · rfl
    · intro i
      exact zero_smul _ _
  have hAnn_sum (j : ℕ) (s : Finset ι) : Annular (∑ i ∈ s, z j i • e i) := by
    induction s using Finset.induction_on with
    | empty => simpa using annular_zero
    | insert i s hi h => rw [Finset.sum_insert hi]; exact annular_add (annular_const_smul _ (he i)) h
  have hAnn (j : ℕ) : Annular (g' j) := annular_add (hg j) (hAnn_sum j Finset.univ)
  have hOrth (j : ℕ) (i : ι) : pairAmp (e i) (g' j) = 0 := by
    dsimp only [g']
    rw [hsum, pair_add_right (hg j).1 (portSum_valid e (fun i => (he i).1) _) (he i).1,
      pairAmp_portSum_right e (fun i => (he i).1) ho]
    simp [z]
  have hSumLp (j : ℕ) :
      ampLp (∑ i, z j i • e i) = ∑ i, z j i • ampLp (e i) := by
    rw [hsum, ampLp_portSum e (fun i => (he i).1), Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · rfl
    · intro i
      exact zero_smul _ _
  have hCorr (i : ι) : Tendsto (fun j => z j i) atTop (𝓝 0) := by
    have h := pair_tendsto (fun _ : ℕ => (he i).1) (fun j => (hg j).1) (he i).1 f.val.property
      tendsto_const_nhds hLim
    simpa only [z, f.property, neg_zero] using h.neg
  have hSum : Tendsto (fun j => ∑ i, z j i • ampLp (e i)) atTop (𝓝 0) := by
    simpa only [zero_smul, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (hCorr i).smul (tendsto_const_nhds (x := ampLp (e i))))
  refine ⟨fun j => ⟨⟨g' j, (hAnn j).1⟩, hOrth j⟩, hAnn, ?_⟩
  change Tendsto (fun j => ampLp (g' j)) atTop (𝓝 (ampLp f.val.val))
  simp_rw [g', ampLp_add ((hg _).1) ((hAnn_sum _ Finset.univ).1), hSumLp]
  simpa only [add_zero] using hLim.add hSum

end FiniteModes

/-- The packet generators use every finite total-count cut on every smooth
annular amplitude orthogonal to the modes. -/
def dialPacketGenerators : Set x.H.E :=
  {v | ∃ (N : ℕ) (f : RemainderAmplitude e), Annular f.val.val ∧
    v = dialTruncatedCoherent x N f.val.val}

/-- Physical linear span of the finite packets in the zero-clock carrier. -/
def dialPhysicalPacketSpace : Submodule ℂ x.H.E :=
  Submodule.span ℂ (dialPacketGenerators x e)

theorem dialPhysicalPacketSpace_packet {v : x.H.E} (hv : v ∈ dialPhysicalPacketSpace x e) :
    finitePacket x v := by
  have h : dialPhysicalPacketSpace x e ≤ dialFinitePackets x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨N, f, hf, rfl⟩
    exact dialTruncatedCoherent_packet x N hf
  exact h hv

theorem dialPhysicalPacketSpace_le : dialPhysicalPacketSpace x e ≤
    dialOrthogonalCoherentSpan (visitSectors x) e :=
  Submodule.span_le.mpr (by rintro _ ⟨N, f, _, rfl⟩; exact dialTruncatedCoherent_mem x e N f)

variable [Fintype ι]

/-- In the physical Hilbert norm the smooth finite packets are dense in
the entire remainder of the prescribed ordinary modes. -/
theorem dialPhysicalPacketSpace_closure (he : ∀ i, Annular (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    (dialPhysicalPacketSpace x e).topologicalClosure =
      dialOrthogonalCoherentSpan (visitSectors x) e := by
  let Z := dialPhysicalPacketSpace x e
  apply le_antisymm
  · exact closure_minimal (dialPhysicalPacketSpace_le x e) (Submodule.isClosed_topologicalClosure _)
  · apply closure_minimal _ (Submodule.isClosed_topologicalClosure Z)
    have hSpan : Submodule.span ℂ (Set.range (fun f : RemainderAmplitude e =>
        (visitSectors x).expVec f.val.val)) ≤ Z.topologicalClosure := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, hg, hLim⟩ := dial_project_annular_approx e he ho f
      have hCoherent := (visitSectors x).expVec_tendsto
        (fun j => (g j).val.property) f.val.property hLim
      change (visitSectors x).expVec f.val.val ∈ closure (Z : Set x.H.E)
      have hj (j : ℕ) : (visitSectors x).expVec (g j).val.val ∈ closure (Z : Set x.H.E) := by
        refine mem_closure_of_tendsto (s := (Z : Set x.H.E))
          (dial_count_tendsto x ((visitSectors x).expVec (g j).val.val)) ?_
        apply Eventually.of_forall
        intro N
        exact Submodule.subset_span (R := ℂ)
          (show dialTruncatedCoherent x N (g j).val.val ∈ dialPacketGenerators x e from
            ⟨N, g j, hg j, rfl⟩)
      exact isClosed_closure.mem_of_tendsto hCoherent (Eventually.of_forall hj)
    exact hSpan

end QG.Scalar.Laboratory
