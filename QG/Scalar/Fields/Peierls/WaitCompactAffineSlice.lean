import QG.Scalar.Fields.Peierls.WaitAffineConstraint
import QG.Scalar.Fields.Peierls.WaitLegendreCarrier
import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

/-! A regular ADM variation through a compactly carried homogeneous slice. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry.Hamiltonian QG.Scalar.Geometry.ADM QG.Canonical.ProperChange
open QG.Scalar.Geometry (HamiltonianFamily regularMetric_of_posDef)
open private affineMetric_symm from QG.Scalar.Fields.Peierls.WaitBoundarySlice
open private tensorLegendreRate_symm from QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice
open private direction_ext from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048

private theorem bounded_parameter {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ s, a s ∈ Metric.ball 0 ε) ∧
      a =ᶠ[𝓝 0] id := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun s => s * b s, contDiff_id.mul b.contDiff, fun s => ?_, ?_⟩
  · by_cases hs : dist s 0 < ε / 2
    · rw [Metric.mem_ball, dist_zero_right, norm_mul]
      rw [Real.norm_eq_abs s, Real.norm_eq_abs (b s), abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg s) b.le_one).trans_lt
        ((by simpa [Real.dist_eq] using hs : |s| < ε / 2).trans (by linarith))
    · have hb : b s = 0 := b.zero_of_le_dist (le_of_not_gt hs)
      simpa [hb] using Metric.mem_ball_self (x := (0 : ℝ)) hε
  · exact b.eventuallyEq_one.mono fun s hs => by
      change s * b s = s
      simp only [show b s = 1 from hs, mul_one]

/-- Compact support of the varying spatial block gives one parameter interval
for every point of the slice. A smooth bounded reparametrization then gives
an unrestricted smooth ADM family with the same first variation. -/
theorem fullCanonicalForm_of_compact_homogeneous_slice {c : Constants}
    {g : Metric4} {φ : Function4} {u : Source} {I : Set ℝ} (hI : IsOpen I)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) (I ×ˢ (univ : Set Space3)))
    (hφ : ContDiffOn ℝ ∞ φ (I ×ˢ (univ : Set Space3)))
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun p => u.1 p i j) (I ×ˢ (univ : Set Space3)))
    (hψ : ContDiffOn ℝ ∞ u.2 (I ×ˢ (univ : Set Space3)))
    (hsym : ∀ p : Four, p.1 ∈ I → (g p).IsSymm ∧ (u.1 p).IsSymm)
    (hPos : ∀ p : Four, p.1 ∈ I → (spatialBlock (g p)).PosDef ∧ 0 < blockLapseSq (g p))
    {t : ℝ} (ht : t ∈ I) {K : Set Space3} (hK : IsCompact K)
    (hU : ∀ y ∉ K, u.1 (t,y) = 0)
    (hSol : ∀ y, fieldEq c g φ (t,y) = 0)
    (hEq : ∀ y, HasDerivAt (fun s : ℝ => fieldEq c (g + s • u.1) (φ + s • u.2) (t,y)) 0 0)
    (hC₀ : SliceConstrained c (affineLegendreSlice c g φ u t 0))
    {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    (hY : ∀ i, ContDiff ℝ 2 (Y i)) (hYK : ∀ i, HasCompactSupport (Y i)) :
    let z := sliceFields c (affineLegendreSlice c g φ u t 0)
    let U := fun y => boundaryLegendreDirection c g φ u (t,y)
    Integrable (fun y => pairing (generator c z slicePotentials m Y y) (U y)) ∧
      fullCanonicalForm (generator c z slicePotentials m Y) U = 0 := by
  let G := affineMetric g u.1
  let Ψ := affineScalar φ u.2
  let H (s : ℝ) (q : Four) := spatialBlock (G s q)
  let N (s : ℝ) (q : Four) := blockLapse (G s q)
  let V (s : ℝ) (j : Axis) (q : Four) := shiftOf (G s q) j
  let S : Set Four := I ×ˢ (univ : Set Space3)
  let W : Set (ℝ × Four) := Prod.snd ⁻¹' S
  let O : Set (ℝ × Four) := {p ∈ W | (H p.1 p.2).PosDef ∧ 0 < blockLapseSq (G p.1 p.2)}
  have hW : IsOpen W := (hI.prod isOpen_univ).preimage continuous_snd
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun p : ℝ × Four => G p.1 p.2 i j) W := by
    change ContDiffOn ℝ ∞ (fun p : ℝ × Four => g p.2 i j + p.1 * u.1 p.2 i j) W
    exact ((hg i j).comp contDiff_snd.contDiffOn (fun _ h => h)).add
      (contDiff_fst.contDiffOn.mul ((hu i j).comp contDiff_snd.contDiffOn (fun _ h => h)))
  have hΨ₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Four => Ψ p.1 p.2) W :=
    (hφ.comp contDiff_snd.contDiffOn (fun _ h => h)).add
      (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn (fun _ h => h)))
  have hSym (p : ℝ × Four) (hp : p ∈ W) : (G p.1 p.2).IsSymm := by
    have hp' : p.2 ∈ S := hp
    exact affineMetric_symm (hsym p.2 hp'.1).1 (hsym p.2 hp'.1).2 p.1
  have hPatch (p : ℝ × Four) (hp : p ∈ O) :=
    exists_parameterADM_patch hW hp.1 hG hSym hp.2.1 hp.2.2
  have hSub {D : Set (ℝ × Four)} (hDW : D ⊆ W)
      (hD : ∀ p ∈ D, (H p.1 p.2).PosDef ∧ 0 < N p.1 p.2 ∧
        assemble (H p.1 p.2) (N p.1 p.2) (fun i => V p.1 i p.2) = G p.1 p.2) : D ⊆ O := by
    intro p hp
    have h := (hD p hp).2.1
    exact ⟨hDW hp,(hD p hp).1, Real.sqrt_pos.mp h⟩
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨D,hD,hpD,hDW,hRec,_,_,_⟩ := hPatch p hp
    exact mem_of_superset (hD.mem_nhds hpD) (hSub hDW hRec)
  have hH (i j : Axis) : ContDiffOn ℝ ∞ (fun p : ℝ × Four => H p.1 p.2 i j) O :=
    (hG i.succ j.succ).mono inter_subset_left
  have hN : ContDiffOn ℝ ∞ (fun p : ℝ × Four => N p.1 p.2) O := by
    intro p hp
    obtain ⟨D,hD,hpD,_,_,_,hS,_⟩ := hPatch p hp
    exact (hS.contDiffAt (hD.mem_nhds hpD)).contDiffWithinAt
  have hV (i : Axis) : ContDiffOn ℝ ∞ (fun p : ℝ × Four => V p.1 i p.2) O := by
    intro p hp
    obtain ⟨D,hD,hpD,_,_,_,_,hS⟩ := hPatch p hp
    exact ((hS i).contDiffAt (hD.mem_nhds hpD)).contDiffWithinAt
  have hΨ := hΨ₀.mono (show O ⊆ W from inter_subset_left)
  have hReg (p : ℝ × Four) (hp : p ∈ O) : (G p.1 p.2).IsSymm ∧
      (H p.1 p.2).PosDef ∧ 0 < blockLapseSq (G p.1 p.2) := ⟨hSym p hp.1,hp.2⟩
  have hAt (y : Space3) : (0,t,y) ∈ O := by
    refine ⟨⟨ht,mem_univ y⟩,?_⟩
    change (spatialBlock (affineMetric g u.1 0 (t,y))).PosDef ∧
      0 < blockLapseSq (affineMetric g u.1 0 (t,y))
    simpa only [affineMetric_zero] using hPos (t,y) ht
  have hAll : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y : Space3, (s,t,y) ∈ O := by
    have hOn := hK.eventually_forall_of_forall_eventually (P := fun s y => (s,t,y) ∈ O) (x₀ := 0) (by
      intro y _
      have hT : Continuous fun z : ℝ × Space3 => (z.1,t,z.2) :=
        continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
      exact hT.continuousAt.eventually (hO.mem_nhds (hAt y)))
    refine hOn.mono fun s hs y => ?_
    by_cases hy : y ∈ K
    · exact hs y hy
    · refine ⟨⟨ht,mem_univ y⟩,?_⟩
      change (spatialBlock (affineMetric g u.1 s (t,y))).PosDef ∧
        0 < blockLapseSq (affineMetric g u.1 s (t,y))
      simpa [affineMetric,hU y hy] using hPos (t,y) ht
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  obtain ⟨a,ha,haB,haId⟩ := bounded_parameter hε
  have ha₀ : a 0 = 0 := haId.self_of_nhds
  have haO (s : ℝ) (y : Space3) : (a s,t,y) ∈ O := hBall (haB s) y
  let A s := affineLegendreSlice c g φ u t (a s)
  let z s := sliceFields c (A s)
  let p : ℝ → Potentials := fun _ => slicePotentials
  have hRec (q : ℝ × Four) (hq : q ∈ O) :
      G q.1 q.2 = assemble (H q.1 q.2) (N q.1 q.2) (fun j => V q.1 j q.2) :=
    (reconstruct_of_blocks (hReg q hq).1 (isUnit_iff_ne_zero.mpr (hq.2.1.det_pos.ne')) hq.2.2.le).symm
  have hP := (boundaryJets_contDiffOn (h := H) (N := N) (V := V) c hO hH hN hV
    (fun q hq => ⟨hq.2.1.det_pos, Real.sqrt_pos.2 hq.2.2⟩)).2.2
  have hPi := boundaryScalarPi_contDiffOn (h := H) (N := N) (V := V) (g := G) (φ := Ψ) hO
    (fun q hq => ⟨hRec q hq,hq.2.1,Real.sqrt_pos.2 hq.2.2⟩) hH hN hV hΨ
  let L (q : ℝ × Space3) : ℝ × Four := (a q.1,t,q.2)
  have hL : ContDiff ℝ ∞ L := (ha.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
  have hJoin {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f O) : ContDiff ℝ ∞ (f ∘ L) :=
    contDiffOn_univ.mp (hf.comp (f := L) hL.contDiffOn (fun q _ => haO q.1 q.2))
  have hM (i j : Axis) : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).metric c (p q.1) q.2 i j) := by
    simp_rw [p, z, sliceFields_metric]
    exact hJoin (hH i j)
  have hT (i j : Axis) : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).momentum c (p q.1) q.2 i j) := by
    simp_rw [p, z, sliceFields_momentum]
    exact hJoin (hP i j)
  have hQ : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).phi q.2) := hJoin hΨ
  have hR : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).pi q.2) := hJoin hPi
  have hF : HamiltonianFamily c z p := ⟨fun i j => (hM i j).of_le (by simp),
    fun i j => (hT i j).of_le (by simp),hQ.of_le (by simp),hR.of_le (by simp)⟩
  have hRegular (s : ℝ) : RegularState c (z s) (p s) := by
    have restrict {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) :
        ContDiff ℝ ∞ (fun y : Space3 => f (s,y)) := hf.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨regularMetric_of_posDef (fun i j => (restrict (hM i j)).of_le (by simp)) (fun y => ?_),
      fun y => ?_,fun i j => (restrict (hT i j)).of_le (by simp),
      (restrict hQ).of_le (by simp),(restrict hR).of_le (by simp)⟩
    · change ((sliceFields c (A s)).metric c slicePotentials y).PosDef
      rw [sliceFields_metric]
      exact (haO s y).2.1
    · change ((sliceFields c (A s)).momentum c slicePotentials y).IsSymm
      rw [sliceFields_momentum]
      have hu (q : Four) (hq : (a s,q) ∈ O) {f : ℝ × Four → ℝ}
          (hf : ContDiffOn ℝ ∞ f O) : ContDiffAt ℝ 2 (fun x => f (a s,x)) q :=
        ((hf.contDiffAt (hO.mem_nhds hq)).comp q (contDiff_const.prodMk contDiff_id).contDiffAt).of_le (by simp)
      have hU : ∀ᶠ q in 𝓝 ((t,y) : Four), (a s,q) ∈ O :=
        ((continuous_const.prodMk continuous_id).continuousAt :
          Tendsto (fun q : Four => (a s,q)) (𝓝 (t,y)) (𝓝 (a s,t,y))).eventually (hO.mem_nhds (haO s y))
      exact tensorLegendreRate_symm (h := H (a s)) (N := N (a s)) (V := V (a s)) (x := (t,y))
        ⟨fun i j => hu _ (haO s y) (hH i j), hu _ (haO s y) hN, fun i => hu _ (haO s y) (hV i),
          hU.mono fun q hq => ⟨hq.2.1,Real.sqrt_pos.2 hq.2.2⟩⟩
  have hConstraints (y : Space3) := affineLegendreSlice_constraint_derivative hO hAll hReg hH hN hV hΨ hSol hEq hC₀ y
  have hC (y : Space3) : HasDerivAt (fun s => QG.Geometry.SpatialSimilarity.scalarResidual c (z s) (p s) y) 0 0 :=
    (hConstraints y).1.congr_of_eventuallyEq (haId.mono fun s hs => by simp only [z,A,p,show a s = s from hs])
  have hShift (i : Axis) (y : Space3) : HasDerivAt
      (fun s => QG.Geometry.SpatialSimilarity.momentumResidual c (z s) (p s) y i) 0 0 :=
    ((hConstraints y).2 i).congr_of_eventuallyEq (haId.mono fun s hs => by simp only [z,A,p,show a s = s from hs])
  have hPair := fullCanonicalForm_compactGauge_of_linearizedConstraints hF (.of_forall hRegular)
    (fun i j => (hM i j).of_le (by simp)) (fun i j => (hT i j).of_le (by simp))
    ((hQ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    ((hR.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) hC hShift hm hmK hY hYK
  have hDir (y : Space3) : direction c z p y = boundaryLegendreDirection c g φ u (t,y) := by
    apply direction_ext
    · ext i j
      change deriv (fun s => (z s).metric c slicePotentials y i j) 0 = _
      simp_rw [z,sliceFields_metric]
      have he : (fun s => (A s).1 y i j) =ᶠ[𝓝 0]
          fun s : ℝ => g (t,y) i.succ j.succ + s * u.1 (t,y) i.succ j.succ :=
        haId.mono fun s hs => by simp only [A,show a s = s from hs]; rfl
      rw [he.deriv_eq]
      exact (hasDerivAt_affine_value (g (t,y) i.succ j.succ) (u.1 (t,y) i.succ j.succ)).deriv
    · ext i j
      change deriv (fun s => (z s).momentum c slicePotentials y i j) 0 = _
      simp_rw [z,sliceFields_momentum]
      have he : (fun s => (A s).2.1 y i j) =ᶠ[𝓝 0]
          fun s => boundaryGeometricMomentum c (G s) (t,y) i j :=
        haId.mono fun s hs => by simp only [A,show a s = s from hs]; rfl
      exact he.deriv_eq
    · change deriv (fun s => Ψ (a s) (t,y)) 0 = u.2 (t,y)
      have he : (fun s => Ψ (a s) (t,y)) =ᶠ[𝓝 0] fun s => Ψ s (t,y) :=
        haId.mono fun s hs => congrArg (fun b => Ψ b (t,y)) hs
      rw [he.deriv_eq]
      change deriv (fun s : ℝ => φ (t,y) + s * u.2 (t,y)) 0 = _
      exact (hasDerivAt_affine_value _ _).deriv
    · have he : (fun s => scalarPi (G (a s), Ψ (a s)) (t,y)) =ᶠ[𝓝 0]
          fun s => scalarPi (G s, Ψ s) (t,y) :=
        haId.mono fun s hs => congrArg (fun b => scalarPi (G b, Ψ b) (t,y)) hs
      exact he.deriv_eq
  rw [show direction c z p = (fun y => boundaryLegendreDirection c g φ u (t,y)) from funext hDir,
    show z 0 = sliceFields c (affineLegendreSlice c g φ u t 0) by simp [z,A,ha₀]] at hPair
  exact hPair

end QG.Scalar.Fields
