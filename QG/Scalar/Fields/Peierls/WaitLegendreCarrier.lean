import QG.Scalar.Fields.Peierls.WaitPeierlsLegendre
import QG.Scalar.Fields.Peierls.PeierlsGaugeEnergy

/-! The geometric Legendre data of the compactly carried causal difference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Geometry.Hamiltonian (Direction pairing)
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
open private affineMetric_symm from QG.Scalar.Fields.Peierls.WaitBoundarySlice

private theorem boundaryLegendreDirection_smooth {c : Constants} {S : Set Four}
    (hS : IsOpen S) {g : Metric4} {φ : Function4} {u : Source}
    (hg : ContDiffOn ℝ ∞ g S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ContDiffOn ℝ ∞ u.1 S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hsym : ∀ p ∈ S, (g p).IsSymm ∧ (u.1 p).IsSymm)
    (hADM : ∀ p ∈ S, (spatialBlock (g p)).PosDef ∧ 0 < blockLapseSq (g p))
    {p : Four} (hp : p ∈ S) :
    (∀ i j, ContDiffAt ℝ ∞
      (fun q => (boundaryLegendreDirection c g φ u q).metric i j) p) ∧
    (∀ i j, ContDiffAt ℝ ∞
      (fun q => (boundaryLegendreDirection c g φ u q).momentum i j) p) ∧
    ContDiffAt ℝ ∞ (fun q => (boundaryLegendreDirection c g φ u q).phi) p ∧
    ContDiffAt ℝ ∞ (fun q => (boundaryLegendreDirection c g φ u q).pi) p := by
  let O : Set (ℝ × Four) := Prod.snd ⁻¹' S
  let G (s : ℝ) := affineMetric g u.1 s
  let Ψ (s : ℝ) := affineScalar φ u.2 s
  have hO : IsOpen O := hS.preimage continuous_snd
  have sp (z : ℝ × Four) (hz : z ∈ O) : z.2 ∈ S := hz
  have hEntries {m : Metric4} (hm : ContDiffOn ℝ ∞ m S) (i j : Index) :
      ContDiffOn ℝ ∞ (fun q => m q i j) S :=
    fun q hq => ((contDiffAt_metric_iff.mp (hm.contDiffAt (hS.mem_nhds hq))) i j).contDiffWithinAt
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z : ℝ × Four => G z.1 z.2 i j) O := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => g z.2 i j + z.1 * u.1 z.2 i j) O
    exact ((hEntries hg i j).comp contDiff_snd.contDiffOn sp).add
      (contDiff_fst.contDiffOn.mul ((hEntries hu i j).comp contDiff_snd.contDiffOn sp))
  have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × Four => Ψ z.1 z.2) O := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => φ z.2 + z.1 * u.2 z.2) O
    exact (hφ.comp contDiff_snd.contDiffOn sp).add
      (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn sp))
  obtain ⟨D,hD,hpD,hDO,hReg,hH,hN,hV⟩ := exists_parameterADM_patch
    (z := (0,p)) (G := fun z : ℝ × Four => G z.1 z.2) hO hp hG
    (fun z hz => affineMetric_symm (hsym z.2 hz).1 (hsym z.2 hz).2 z.1)
    (by simpa only [G, affineMetric_zero] using (hADM p hp).1)
    (by simpa only [G, affineMetric_zero] using (hADM p hp).2)
  let h (s : ℝ) (q : Four) := spatialBlock (G s q)
  let N (s : ℝ) (q : Four) := blockLapse (G s q)
  let V (s : ℝ) (i : Axis) (q : Four) := shiftOf (G s q) i
  have hP := (boundaryJets_contDiffOn (h := h) (N := N) (V := V) c hD hH hN hV
    (fun z hz => ⟨(hReg z hz).1.det_pos, (hReg z hz).2.1⟩)).2.2
  have hπ := boundaryScalarPi_contDiffOn (h := h) (N := N) (V := V)
    (g := G) (φ := Ψ) hD
    (fun z hz => ⟨(hReg z hz).2.2.symm, (hReg z hz).1, (hReg z hz).2.1⟩)
    hH hN hV (hΨ.mono hDO)
  exact ⟨fun i j => (hEntries hu i.succ j.succ).contDiffAt (hS.mem_nhds hp),
    fun i j => parameterRate_contDiffAt ((hP i j).contDiffAt (hD.mem_nhds hpD)),
    hψ.contDiffAt (hS.mem_nhds hp), parameterRate_contDiffAt (hπ.contDiffAt (hD.mem_nhds hpD))⟩

private theorem boundaryLegendreDirection_zero_of_germ {c : Constants}
    {g : Metric4} {φ : Function4} {u : Source} {p : Four}
    (hu : ZeroPerturbationGerm u p) :
    (∀ i j, (boundaryLegendreDirection c g φ u p).metric i j = 0) ∧
    (∀ i j, (boundaryLegendreDirection c g φ u p).momentum i j = 0) ∧
    (boundaryLegendreDirection c g φ u p).phi = 0 ∧
    (boundaryLegendreDirection c g φ u p).pi = 0 := by
  have hM (s : ℝ) : affineMetric g u.1 s =ᶠ[𝓝 p] g :=
    hu.1.mono fun q hq => by simp [affineMetric, show u.1 q = 0 from hq]
  have hF (s : ℝ) : affineScalar φ u.2 s =ᶠ[𝓝 p] φ :=
    hu.2.mono fun q hq => by simp [affineScalar, show u.2 q = 0 from hq]
  have hD {f f' : Function4} (he : f =ᶠ[𝓝 p] f') (i : Index) : d4 f i p = d4 f' i p :=
    congrArg (fun A : Four →L[ℝ] ℝ => A (unit4 i)) he.fderiv_eq
  have hP (s : ℝ) : boundaryGeometricMomentum c (affineMetric g u.1 s) p =
      boundaryGeometricMomentum c g p := by
    have hH (i j : Axis) (k : Index) :
        d4 (fun q => spatialBlock (affineMetric g u.1 s q) i j) k p =
          d4 (fun q => spatialBlock (g q) i j) k p :=
      hD ((hM s).fun_comp (fun B => spatialBlock B i j)) k
    have hV (i : Axis) (k : Index) :
        d4 (fun q => shiftOf (affineMetric g u.1 s q) i) k p =
          d4 (fun q => shiftOf (g q) i) k p :=
      hD ((hM s).fun_comp (fun B => shiftOf B i)) k
    have hK : secondForm (fun q => spatialBlock (affineMetric g u.1 s q))
        (fun q => blockLapse (affineMetric g u.1 s q))
        (fun i q => shiftOf (affineMetric g u.1 s q) i) p =
        secondForm (fun q => spatialBlock (g q)) (fun q => blockLapse (g q))
          (fun i q => shiftOf (g q) i) p := by
      funext i j
      simp only [secondForm, lapseCurvature, normalD, shiftLower, hH, hV, (hM s).self_of_nhds]
    unfold boundaryGeometricMomentum
    dsimp only
    rw [hK, (hM s).self_of_nhds]
  have hπ (s : ℝ) : scalarPi (affineMetric g u.1 s, affineScalar φ u.2 s) p = scalarPi (g,φ) p := by
    simp only [scalarPi, (hM s).self_of_nhds, hD (hF s)]
  refine ⟨fun i j => ?_, fun i j => ?_, hu.2.self_of_nhds, ?_⟩
  · simp [boundaryLegendreDirection, boundarySpatialVariation, spatialBlock,
      show u.1 p = 0 from hu.1.self_of_nhds]
  · simp [boundaryLegendreDirection, hP]
  · simp [boundaryLegendreDirection, hπ]

/-- At each interior date the actual causal difference has smooth spatial
Legendre slots with a single compact carrier, including both momenta. -/
theorem wait_causalDifferenceLegendre_compact {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J r a : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a)
    {t : ℝ} (ht : t ∈ interior d i) :
    let U (y : Space3) := boundaryLegendreDirection c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) (r - a) (t,y)
    (∀ j k, ContDiff ℝ ∞ (fun y => (U y).metric j k)) ∧
    (∀ j k, ContDiff ℝ ∞ (fun y => (U y).momentum j k)) ∧
    ContDiff ℝ ∞ (fun y => (U y).phi) ∧ ContDiff ℝ ∞ (fun y => (U y).pi) ∧
    ∃ K : Set Space3, IsCompact K ∧ ∀ y ∉ K, U y = ⟨0,0,0,0⟩ := by
  let I := interior d i
  let S : Set Four := Prod.fst ⁻¹' I
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let L (p : Four) := boundaryLegendreDirection c g φ (r - a) p
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_fst
  have hg : ContDiffOn ℝ ∞ g S := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_metric_iff.mpr
    intro j k
    have H := (waitWaveCoefficient_smooth e hd hi (.metric j k)).mono
      (fun _ h => ⟨h, mem_univ _⟩ : S ⊆ I ×ˢ univ)
    exact H.contDiffAt (hS.mem_nhds hp)
  have hφ : ContDiffOn ℝ ∞ φ S := (waitWaveCoefficient_smooth e hd hi .scalar).mono
    (fun _ h => ⟨h, mem_univ _⟩)
  have hmetric : ContDiffOn ℝ ∞ (r - a).1 S :=
    contDiffOn_infty.mpr fun n => (hr.1 n).1.sub (ha.1 n).1
  have hscalar : ContDiffOn ℝ ∞ (r - a).2 S :=
    contDiffOn_infty.mpr fun n => (hr.1 n).2.sub (ha.1 n).2
  have hreg := (actualWait_metric_regularity (e := e) hd hi).2.2
  have hs (y : Space3) := boundaryLegendreDirection_smooth (c := c) (u := r - a) hS hg hφ hmetric hscalar
    (fun p hp => ⟨(hreg p hp).1, (hr.2 p hp).1.sub (ha.2 p hp).1⟩)
    (fun p hp => actualWait_positive_blocks hd hi hp) (show (t,y) ∈ S from ht)
  have hspan : Icc t t ⊆ I := by simpa using ht
  obtain ⟨R,hR⟩ := hrCarry hspan
  obtain ⟨A,hA⟩ := haCarry hspan
  let K := Metric.closedBall (0 : Space3) (max R A)
  have hz (y : Space3) (hy : y ∉ K) : ZeroPerturbationGerm (r-a) (t,y) := by
    have hfar : max R A < ‖y‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hy
    obtain ⟨hRm,hRs⟩ := hR (t,y) (by simp) ((le_max_left ..).trans_lt hfar)
    obtain ⟨hAm,hAs⟩ := hA (t,y) (by simp) ((le_max_right ..).trans_lt hfar)
    exact ⟨(hRm.sub hAm).trans (by simp), (hRs.sub hAs).trans (by simp)⟩
  have hs' {f : Four → ℝ} (hc : ∀ y : Space3, ContDiffAt ℝ ∞ f (t,y)) :
      ContDiff ℝ ∞ (fun y : Space3 => f (t,y)) :=
    contDiff_iff_contDiffAt.mpr fun y => (hc y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun j k => hs' (f := fun p => (L p).metric j k) (fun y => (hs y).1 j k),
    fun j k => hs' (f := fun p => (L p).momentum j k) (fun y => (hs y).2.1 j k),
    hs' (f := fun p => (L p).phi) (fun y => (hs y).2.2.1),
    hs' (f := fun p => (L p).pi) (fun y => (hs y).2.2.2),
    K, isCompact_closedBall _ _, fun y hy => ?_⟩
  obtain ⟨hk,hm,hq,hp⟩ := boundaryLegendreDirection_zero_of_germ (c := c)
    (g := g) (φ := φ) (hz y hy)
  change L (t,y) = ⟨0,0,0,0⟩
  have h₁ : (L (t,y)).metric = 0 := Matrix.ext hk
  have h₂ : (L (t,y)).momentum = 0 := Matrix.ext hm
  change (L (t,y)).phi = 0 at hq
  change (L (t,y)).pi = 0 at hp
  generalize L (t,y) = U at h₁ h₂ hq hp ⊢
  cases U
  simp_all

/-- The compact causal slice is in spatial Lebesgue L². -/
theorem wait_causalDifferenceLegendre_memLp {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J r a : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a)
    {t : ℝ} (ht : t ∈ interior d i) :
    CanonicalDirectionL2 (fun y => boundaryLegendreDirection c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) (r - a) (t,y)) := by
  obtain ⟨hm,hp,hq,hπ,K,hK,h₀⟩ := wait_causalDifferenceLegendre_compact e hd hi hr ha hrCarry haCarry ht
  refine ⟨fun j k => (hm j k).continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hK ?_),
    fun j k => (hp j k).continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hK ?_),
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hK ?_),
    hπ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hK ?_)⟩ <;>
    intro y hy <;> rw [h₀ y hy] <;> rfl

end QG.Scalar.Fields
