import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteWave
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryEnergy

/-! Finite-regularity energy of the physical subsidiary wave. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private waveCoordinateDerivative waveNormal waveSpatial from QG.Scalar.Fields.Slices.ADMScalarLower
open private stateDeriv_eq_fderiv state_germ from QG.Scalar.Geometry.Spacetime.ADMScalarLocalUniqueness
open private coordinateJet_bound from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryEnergy
open private linearMap_apply_sum_coordinates from QG.Scalar.Fields.Peierls.WaitGaugeFramedCoupling
open private d4_eventuallyEq_of_germ from QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy

private theorem scalarLower_continuousOn {g : Metric4} {N : Function4} {V : Four → Axis → ℝ} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S)
    (hdet : ∀ p ∈ S, (g p).det ≠ 0)
    (hN : ContDiffOn ℝ 1 N S) (hn : ∀ p ∈ S, N p ≠ 0)
    (hV : ∀ k, ContDiffOn ℝ 1 (fun p => V p k) S) (U : ADMFirstOrderState) :
    ContinuousOn (fun p => admScalarLower g N V p U) S := by
  have hW (j : Axis) : ContinuousOn (fun _ : Four => U.2.1 j) S := continuousOn_const
  have hD (k : Index) : ContinuousOn (fun p => waveCoordinateDerivative (N p) (V p) k U) S := by
    refine Fin.cases ?_ (fun j => hW j) k
    simp only [waveCoordinateDerivative, Fin.cases_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, waveNormal, waveSpatial, LinearMap.fst_apply,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]
    exact (hN.continuousOn.mul continuousOn_const).add
      (continuousOn_finsetSum _ fun j _ => (hV j).continuousOn.mul (hW j))
  have hG (i j : Index) := (inv_contDiffOn_entries hg hdet i j).continuousOn
  have hΓ (k i j : Index) := (contDiffOn_connection_entries_two hS hg hdet k i j).continuousOn
  have hC : ContinuousOn (fun p => ∑ i : Index, ∑ j : Index, (g p)⁻¹ i j *
      ∑ k : Index, connection g p k i j * waveCoordinateDerivative (N p) (V p) k U) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hG i j).mul (continuousOn_finsetSum _ fun k _ => (hΓ k i j).mul (hD k))
  have hd {f : Function4} (hf : ContDiffOn ℝ 1 f S) (i : Index) : ContinuousOn (d4 f i) S :=
    (contDiffOn_d4_of_succ (n := 0) hS hf i).continuousOn
  have hNormal {f : Function4} (hf : ContDiffOn ℝ 1 f S) :
      ContinuousOn (admNormalD V f) S :=
    (hd hf 0).sub (continuousOn_finsetSum _ fun k _ => (hV k).continuousOn.mul (hd hf k.succ))
  have hL : ContinuousOn (fun p => admNormalD V N p * U.1 +
      ∑ k : Axis, admNormalD V (fun q => V q k) p * U.2.1 k) S :=
    ((hNormal hN).mul continuousOn_const).add
    (continuousOn_finsetSum _ fun k _ => (hNormal (hV k)).mul (hW k))
  simp only [admScalarLower_apply]
  exact ((hN.continuousOn.neg.mul hC).sub (hL.div hN.continuousOn hn)).prodMk
    ((continuousOn_pi.mpr fun (i : Axis) =>
      ((hd hN i.succ).mul continuousOn_const).add
        (continuousOn_finsetSum _ fun k _ => (hd (hV k) i.succ).mul (hW k))).prodMk
      (hN.continuousOn.mul continuousOn_const))

private theorem lower_norm_on_compact_finite {g : Metric4} {N : Function4} {V : Four → Axis → ℝ}
    {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S) (hdet : ∀ p ∈ S, (g p).det ≠ 0)
    (hN : ContDiffOn ℝ 1 N S) (hn : ∀ p ∈ S, N p ≠ 0)
    (hV : ∀ k, ContDiffOn ℝ 1 (fun p => V p k) S) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ w, ‖admScalarLower g N V p w‖ ≤ C * ‖w‖ := by
  let L (p : Four) := (admScalarLower g N V p).toContinuousLinearMap
  have hs (w : ADMFirstOrderState) : ContinuousOn (fun p => L p w) S :=
    scalarLower_continuousOn hS hg hdet hN hn hV w
  let e := (Module.Basis.singleton Unit ℝ).prod ((Pi.basisFun ℝ Axis).prod (Module.Basis.singleton Unit ℝ))
  have hL : ContinuousOn L S := by
    have hEq : L = fun p => ∑ j, (e.coord j).toContinuousLinearMap.smulRight (L p (e j)) := by
      funext p
      apply ContinuousLinearMap.ext
      intro w
      simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', ← map_smul, ← map_sum]
      congr 1
      exact (e.sum_repr w).symm
    rw [hEq]
    exact continuousOn_finsetSum _ fun j _ =>
      ((ContinuousLinearMap.smulRightL ℝ ADMFirstOrderState ADMFirstOrderState
        (e.coord j).toContinuousLinearMap).continuous.comp_continuousOn (hs (e j)))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hL.mono hKS)
  exact ⟨max 0 C,le_max_left ..,fun p hp w =>
    ((L p).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((hC p hp).trans (le_max_right ..)) (norm_nonneg _))⟩

private theorem state_contDiffOn_one {N : Function4} {V : Four → Axis → ℝ} {u : Function4}
    {S : Set Four} (hS : IsOpen S) (hN : ContDiffOn ℝ 1 N S)
    (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) S)
    (hn : ∀ p ∈ S, N p ≠ 0) (hu : ContDiffOn ℝ 2 u S) :
    ContDiffOn ℝ 1 (admScalarWaveState N V u) S := by
  have hd (i : Index) : ContDiffOn ℝ 1 (d4 u i) S := contDiffOn_d4_of_succ (n := 1) hS hu i
  exact ((hd 0).sub (ContDiffOn.sum fun j _ => (hV j).mul (hd j.succ)) |>.div hN hn).prodMk
    ((contDiffOn_pi.mpr fun j : Axis => hd j.succ).prodMk (hu.of_le (by norm_num)))

private theorem contDiff_cutoff_mul {S : Set Four} {χ f : Function4} {n : ℕ∞ω}
    (hS : IsOpen S) (hχ : ContDiff ℝ n χ) (hsub : tsupport χ ⊆ S)
    (hf : ContDiffOn ℝ n f S) : ContDiff ℝ n (fun p => χ p * f p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ S
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hS.mem_nhds hp))
  · have hn : (tsupport χ)ᶜ ∈ 𝓝 p := (isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hp (hsub h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

private theorem lower_eq_of_germ {g g' : Metric4} {N N' : Function4} {V V' : Four → Axis → ℝ}
    {p : Four} (hg : g =ᶠ[𝓝 p] g') (hN : N =ᶠ[𝓝 p] N') (hV : V =ᶠ[𝓝 p] V')
    (w : ADMFirstOrderState) : admScalarLower g N V p w = admScalarLower g' N' V' p w := by
  have hND (i : Index) : d4 N i p = d4 N' i p := (d4_eventuallyEq_of_germ hN i).eq_of_nhds
  have hVD (a : Axis) (i : Index) : d4 (fun q => V q a) i p = d4 (fun q => V' q a) i p :=
    (d4_eventuallyEq_of_germ (hV.mono fun q hq => congrFun hq a) i).eq_of_nhds
  have hΓ (a i j : Index) : connection g p a i j = connection g' p a i j := by
    have hG (i j k : Index) : d4 (fun q => g q i j) k p = d4 (fun q => g' q i j) k p :=
      (d4_eventuallyEq_of_germ (hg.mono fun q hq => congrArg (fun M : Tensor => M i j) hq) k).eq_of_nhds
    simp only [connection, hg.eq_of_nhds, hG]
  simp only [admScalarLower_apply, admNormalD, hND, hVD, hΓ, hN.eq_of_nhds, hV.eq_of_nhds, hg.eq_of_nhds]

private theorem admWaveStateD_eq_of_germ {U W : Four → ADMFirstOrderState} {p : Four}
    (he : U =ᶠ[𝓝 p] W) (i : Index) : admWaveStateD U i p = admWaveStateD W i p := by
  have hF (f : ADMFirstOrderState → ℝ) : d4 (f ∘ U) i p = d4 (f ∘ W) i p :=
    (d4_eventuallyEq_of_germ (he.mono fun q hq => congrArg f hq) i).eq_of_nhds
  exact Prod.ext (hF Prod.fst) (Prod.ext (funext fun j => hF fun u => u.2.1 j) (hF fun u => u.2.2))

private theorem equation_lower_on_compact {h : Four → Mat3} {N u : Function4} {V : Four → Axis → ℝ}
    {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hh : ∀ p ∈ S, (h p).PosDef) (hN : ContDiffOn ℝ 1 N S)
    (hV : ∀ i, ContDiffOn ℝ 1 (fun p => V p i) S)
    (hNp : ∀ p ∈ S, 0 < N p) (hu : ContDiffOn ℝ 2 u S) {p : Four} (hp : p ∈ K) :
    let g : Metric4 := fun q => assemble (h q) (N q) (V q)
    let U := admScalarWaveState N V u
    admWaveStateD U 0 p +
        ∑ k : Axis, admWaveSymbol (h p) (N p) (V p) (fun j => axis k j)
          (admWaveStateD U k.succ p) =
      admScalarLower g N V p (U p) + admScalarForcing (N p) (box g u p) := by
  classical
  intro g U
  obtain ⟨χ,hχ,_,hχS,hχRange,hχOne⟩ := exists_admNeighborhoodCutoff hS hK hKS
  let H (q : Four) := if q ∈ S then h q else 1
  let A (q : Four) := 1 - χ q + χ q * N q
  let B (q : Four) (j : Axis) := χ q * V q j
  let f (q : Four) := χ q * u q
  have hH (q : Four) : (H q).PosDef := by
    by_cases hq : q ∈ S
    · simpa only [H,ite_eq_left hq] using hh q hq
    · simpa only [H,ite_eq_right hq] using (Matrix.PosDef.one : (1 : Mat3).PosDef)
  have hAs : ContDiff ℝ 1 A := (contDiff_const.sub (hχ.of_le (by simp))).add
    (contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS hN)
  have hBs (j : Axis) : ContDiff ℝ 1 (fun q => B q j) := contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS (hV j)
  have hf : ContDiff ℝ 2 f := contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS hu
  have hAp (q : Four) : 0 < A q := by
    by_cases hq : q ∈ S
    · have hχ01 := hχRange (mem_range_self q)
      by_cases he : χ q = 0
      · simp [A, he]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hχ01.2)
          (mul_pos (lt_of_le_of_ne hχ01.1 (Ne.symm he)) (hNp q hq))
    · have hχ0 := image_eq_zero_of_notMem_tsupport (show q ∉ tsupport χ from fun hq' => hq (hχS hq'))
      simp [A, hχ0]
  have hHn : H =ᶠ[𝓝 p] h := by
    filter_upwards [(show S ∈ 𝓝 p from hS.mem_nhds (hKS hp))] with q hq
    simp [H,hq]
  have hAn : A =ᶠ[𝓝 p] N := (hχOne p hp).mono fun q hq => by simp [A,hq]
  have hBn : B =ᶠ[𝓝 p] V := (hχOne p hp).mono fun q hq => by funext j; simp [B,hq]
  have hfn : f =ᶠ[𝓝 p] u := (hχOne p hp).mono fun q hq => by simp [f,hq]
  have hgn : (fun q => assemble (H q) (A q) (B q)) =ᶠ[𝓝 p] g := by
    filter_upwards [hHn,hAn,hBn] with q hHq hAq hBq
    simp [g,hHq,hAq,hBq]
  have hUn : admScalarWaveState A B f =ᶠ[𝓝 p] U := state_germ hAn hBn hfn
  have he := admScalarWaveState_equation_lower hH hBs hAs hAp hf p
  dsimp only at he
  simpa only [admWaveStateD_eq_of_germ hUn, lower_eq_of_germ hgn hAn hBn,
    hHn.eq_of_nhds,hAn.eq_of_nhds,hBn.eq_of_nhds,hUn.eq_of_nhds,box_eq_of_germ hgn hfn] using he


private theorem subsidiaryForce_bound_on_compact_finite {c : Constants} {g : Metric4} {φ : Function4}
    {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (hφ : ContDiffOn ℝ 2 φ S) :
    ∃ M ≥ 0, ∀ p ∈ K, ∀ k z, |subsidiaryForce c g φ p k z| ≤ M * ‖z‖ := by
  classical
  let W (p : Four) (k : Index) (j : Index × Option Index) :=
    subsidiaryForce c g φ p k (Pi.single j 1)
  have hW : ContinuousOn W S := continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun j =>
    (subsidiaryForce_contDiffOn_one hS hg hu hφ c (z := fun _ => Pi.single j 1)
      (fun _ => contDiffOn_const) k).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hW.mono hKS)
  let m := max 0 M
  have hm : 0 ≤ m := le_max_left ..
  have hw (p : Four) (hp : p ∈ K) (k : Index) (j : Index × Option Index) :
      |W p k j| ≤ m := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (W p k) j |>.trans (norm_le_pi_norm (W p) k)).trans
      ((hM p hp).trans (le_max_right ..))
  refine ⟨Fintype.card (Index × Option Index) * m, by positivity, fun p hp k z => ?_⟩
  rw [linearMap_apply_sum_coordinates]
  calc
    _ ≤ ∑ j, |W p k j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Index × Option Index, m * ‖z‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, ← Real.norm_eq_abs (z j)]
      exact mul_le_mul (hw p hp k j) (norm_le_pi_norm z j) (norm_nonneg _) hm
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- A compact portion of the classical subsidiary system has a homogeneous
energy bound with the actual ADM energy and flux on a neighborhood of the compact set. -/
theorem ReducedEinsteinScalar.subsidiary_energy_on_compact_finite
    {c : Constants} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {φ : Function4} {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hh : ∀ p ∈ S, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) S)
    (hN : ContDiffOn ℝ 1 N S) (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) S)
    (hNp : ∀ p ∈ S, 0 < N p) (hφ : ContDiffOn ℝ 2 φ S) :
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S) →
    (∀ p ∈ S, (g p).IsSymm) → (∀ p ∈ S, IsUnit (g p).det) →
    (∀ p ∈ S, ReducedEinsteinScalar c g φ p) →
    let U (p : Four) (i : Index) := admScalarWaveState N V (harmonicSource g i) p
    ∃ E : Function4, ∃ F : Axis → Function4, ∃ C ≥ 0,
      ContDiff ℝ 1 E ∧ (∀ k, ContDiff ℝ 1 (F k)) ∧ (∀ p, 0 ≤ E p) ∧
      (∀ p ∈ K, E p = admWaveSystemEnergy (h p) (U p)) ∧
      (∀ p ∈ K, ∀ k, F k p = admWaveSystemFlux (h p) (N p) (V p) (U p) k) ∧
      (∀ p ∈ K, |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ C * E p) := by
  intro g hg hs hu hReduced U
  let u := harmonicSource g
  have hUs := harmonicSource_contDiffOn_two hS hg hu
  have hNz p hp := (hNp p hp).ne'
  have hZ (i : Index) : ContDiffOn ℝ 1 (fun p => U p i) S := state_contDiffOn_one hS hN hV hNz (hUs i)
  obtain ⟨B,hB₀,hLower⟩ := lower_norm_on_compact_finite hS hK hKS hg
    (fun p hp => (hu p hp).ne_zero) hN hNz hV
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hKS)
  obtain ⟨J,hJ,hFn⟩ := subsidiaryForce_bound_on_compact_finite hS hK hKS hg hu hφ (c := c)
  have hD : ContinuousOn (fun p => admJetFactor (N p) (V p)) S := by
    unfold admJetFactor
    exact continuousOn_const.add (hN.continuousOn.abs.add
      (continuousOn_finsetSum _ fun j _ => (hV j).continuousOn.abs))
  obtain ⟨D,hDn⟩ := hK.exists_bound_of_continuousOn (hD.mono hKS)
  have hBox (p : Four) (hp : p ∈ K) (i : Index) : |box g (u i) p| ≤ J * |D| * ‖U p‖ := by
    have hd : admJetFactor (N p) (V p) ≤ |D| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hDn p hp).trans (le_abs_self D))
    rw [ReducedEinsteinScalar.subsidiaryWave_firstJet_three hS hg hs hu hφ hReduced (hKS hp) i]
    refine (hFn p hp i _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((coordinateJet_bound u (hNz p (hKS hp))).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hJ
  let L := B + |M| * (J * |D|)
  have hL : 0 ≤ L := add_nonneg hB₀ (mul_nonneg (abs_nonneg _) (mul_nonneg hJ (abs_nonneg _)))
  have hP (p : Four) (hp : p ∈ K) (i : Index) :
      ‖fderiv ℝ (fun q => U q i) p (unit4 0) + ∑ k : Axis, admWaveSymbol (h p)
        (N p) (V p) (fun j => axis k j) (fderiv ℝ (fun q => U q i) p (unit4 k.succ))‖ ≤ L * ‖U p‖ := by
    have hi := ((hZ i).contDiffAt (hS.mem_nhds (hKS hp))).differentiableAt one_ne_zero
    simp_rw [← stateDeriv_eq_fderiv hi]
    rw [equation_lower_on_compact hS hK hKS hh hN hV hNp (hUs i) hp]
    change ‖admScalarLower g N V p (U p i) + admScalarForcing (N p) (box g (u i) p)‖ ≤ _
    have hBnd : ‖admScalarLower g N V p (U p i)‖ ≤ B * ‖U p‖ :=
      (hLower p hp _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U p) i) hB₀)
    have hForce : ‖admScalarForcing (N p) (box g (u i) p)‖ ≤ |M| * (J * |D|) * ‖U p‖ := by
      simp only [admScalarForcing, Prod.norm_def, norm_zero, max_self]
      rw [max_eq_left (norm_nonneg _), norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
      have hMp : |N p| ≤ |M| := by simpa only [← Real.norm_eq_abs] using ((hM p hp).trans (le_abs_self M))
      exact mul_le_mul hMp (hBox p hp i) (abs_nonneg _) (abs_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hBnd hForce).trans_eq (by dsimp [L]; ring))
  obtain ⟨C,hC,hbulk⟩ := admWaveSystem_bulk_on_compact hS hK hKS hh hB hN hV
    (fun i => (hZ i).differentiableOn one_ne_zero) hL hP
  obtain ⟨hE,hF⟩ := admWaveSystem_energy_flux_smooth (U := U) hB hN hV hZ
  obtain ⟨χ,hχ,_,hχS,hχRange,hχOne⟩ := exists_admNeighborhoodCutoff hS hK hKS
  let e (p : Four) := admWaveSystemEnergy (h p) (U p)
  let f (k : Axis) (p : Four) := admWaveSystemFlux (h p) (N p) (V p) (U p) k
  let E (p : Four) := χ p * e p
  let F (k : Axis) (p : Four) := χ p * f k p
  have hEg (p : Four) (hp : p ∈ K) : E =ᶠ[𝓝 p] e := (hχOne p hp).mono fun q hq => by simp [E,hq]
  have hFg (p : Four) (hp : p ∈ K) (k : Axis) : F k =ᶠ[𝓝 p] f k :=
    (hχOne p hp).mono fun q hq => by simp [F,hq]
  refine ⟨E,F,C,hC,contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS hE,
    fun k => contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS (hF k), ?_,
    fun p hp => (hEg p hp).eq_of_nhds, fun p hp k => (hFg p hp k).eq_of_nhds, ?_⟩
  · intro p
    by_cases hp : p ∈ S
    · exact mul_nonneg (hχRange (mem_range_self p)).1 (admWaveSystemEnergy_nonneg (hh p hp) _)
    · have he := image_eq_zero_of_notMem_tsupport (show p ∉ tsupport χ from fun hp' => hp (hχS hp'))
      simp [E,he]
  · intro p hp
    rw [(hEg p hp).eq_of_nhds, (d4_eventuallyEq_of_germ (hEg p hp) 0).eq_of_nhds]
    simp_rw [(d4_eventuallyEq_of_germ (hFg p hp _) _).eq_of_nhds]
    exact hbulk p hp

end QG.Scalar.Geometry.Gauge
