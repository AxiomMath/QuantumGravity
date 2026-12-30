import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceSum
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourcePhase
import QG.Scalar.Scattering.Delay.DelayOrthogonalPieces
import QG.Scalar.Scattering.Gram

/-! Strong decay of the fitted source projection on original free Fock orbits. -/

noncomputable section

open Set Filter MeasureTheory QG.Scalar.Binding
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Recognition Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock
open BindingSourceBundle (InternalFibre MomentumBundle)
open private toPhysicalMomentum fittedSourceCellTrial fittedSourceCellProjection_vacuum
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite
open private sectorSourcePhase sourceFibrePhase sourceFibreEnergy sourceFibreEnergy_measurable
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourcePhase
open private withoutVacuum withoutVacuum_wave pointColumns pointColumns_spec
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
open private trialNormalization trialSpatialChart_quasi from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private projection_norm_sq_summable from QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem toPhysicalMomentum_wave {c : Constants} {x : Realized c}
    (v : x.H.E) (n : ℕ) (s : Spins (n+1)) :
    ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
      toPhysicalMomentum x v P n s q =
        (trialNormalization c : ℂ) * fibreWave x v P n q s := by
  let w := withoutVacuum v
  filter_upwards [trialPositiveBundle_ae x w n s, withoutVacuum_wave v n] with P ha hb
  filter_upwards [ha, hb] with q hq hw
  exact hq.trans (congrArg (fun a : Spins (n+1) → ℂ => (trialNormalization c : ℂ) * a s) hw)

private theorem sourceFibre_forward {c : Constants} (P : Space3) {n : ℕ} (q : Shell n) (t : ℝ) :
    forward c.hbar t (freeTotal c.hbar (atSpatial c P q)).1 = cis (-(t * sourceFibreEnergy c P q)) := by
  have htime : (freeTotal c.hbar (atSpatial c P q)).1 = c.hbar * sourceFibreEnergy c P q := by
    rw [Boson.freeTotal_time, sourceFibreEnergy, Finset.mul_sum]
  have he : t * (freeTotal c.hbar (atSpatial c P q)).1 / c.hbar = t * sourceFibreEnergy c P q := by
    rw [htime]
    field_simp [c.quantum.ne']
  simp only [cis, forward, he, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem toPhysicalMomentum_free {c : Constants} {x : Realized c} (v : x.H.E) (t : ℝ) :
    ∀ᵐ P : Space3 ∂volume, toPhysicalMomentum x (x.F.free t v) P =
      sourceFibrePhase c P t (toPhysicalMomentum x v P) := by
  have h (n : ℕ) (s : Spins (n+1)) : ∀ᵐ P : Space3 ∂volume,
      toPhysicalMomentum x (x.F.free t v) P n s =
        sectorSourcePhase c P t n (toPhysicalMomentum x v P n s) := by
    have he := fock_energy_bounded_wave x.F (forwardBB c.hbar t) (n+1) v
    have hW : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
        fibreWave x (x.F.free t v) P n q =
          forward c.hbar t (freeTotal c.hbar (atSpatial c P q)).1 • fibreWave x v P n q :=
      Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae he)
    filter_upwards [hW, toPhysicalMomentum_wave (x.F.free t v) n s,
      toPhysicalMomentum_wave v n s] with P hW h₁ h₂
    apply Lp.ext
    filter_upwards [hW, h₁, h₂, trialPhaseIsometry_ae volume
      ((sourceFibreEnergy_measurable c P n).const_mul t).neg (toPhysicalMomentum x v P n s)]
      with q hq hu hv hf
    change toPhysicalMomentum x (x.F.free t v) P n s q = _
    rw [hu, hq, Pi.smul_apply, smul_eq_mul, sourceFibre_forward, show
      sectorSourcePhase c P t n (toPhysicalMomentum x v P n s) q = _ from hf, hv]
    simp only [Pi.neg_apply]
    ring
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with P hP
  exact lp.ext (funext fun n => lp.ext (funext (hP n)))

private theorem sourceFibrePhase_finite_projection {c : Constants} (ϑ : Cutoff) (P : Space3)
    (A : InternalFibre →L[ℂ] InternalFibre) (hA : IsStarProjection A)
    (hf : FiniteDimensional ℂ A.toLinearMap.range)
    (h0 : ∀ w ∈ A.toLinearMap.range, w 0 = 0) (u : InternalFibre) :
    Tendsto (fun t => A (sourceFibrePhase c P t u)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨_, hr, he⟩ := pointColumns_spec A hA hf
  have hconst {w : InternalFibre} : Tendsto (fun _ : ℝ => w) (cocompact ℝ) (𝓝 w) :=
    tendsto_const_nhds
  simp only [he]
  simpa only [zero_smul, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun a _ =>
      (sourceFibrePhase_weak (c := c) ϑ P u _ (h0 _ (hr a))).smul hconst

private theorem momentumBundle_norm_sq (f : MomentumBundle) :
    ‖f‖ ^ 2 = ∫ P, ‖f P‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun P =>
    (norm_sq_eq_re_inner (𝕜 := ℂ) (f P)).symm)

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (R : Fit d V)
    (massFloor high : ℝ)

/-- Each finite-list source cell projection has strong free decay at
both ends on every vector of the original carrier. -/
theorem fittedSourceCellProjection_decays (j : ℕ) {l : ℕ} (v : Fin l → x.H.E) :
    decaysOnFree x (fittedSourceCellProjection R massFloor high j v) := by
  obtain ⟨A, _, hAction, hA⟩ := fittedSourceCellProjection_finite R massFloor high j v
  let T := fittedSourceCellTrial R massFloor high j v
  let Q := fittedSourceCellProjection R massFloor high j v
  let B := trialBundleLift x T
  intro out u
  let W (t : ℝ) := toPhysicalMomentum x (x.F.free t u)
  let G (t : ℝ) := B (W t)
  have hnorm (t : ℝ) : ‖G t‖ = ‖Q (x.F.free t u)‖ := by
    let p := withoutVacuum (x.F.free t u)
    change ‖trialBundleLift x T (trialPositiveBundle x p)‖ = _
    rw [trialBundleLift_apply, (trialPositiveBundle x).norm_map]
    change ‖Q (x.F.free t u - x.F.number.P {0} (x.F.free t u))‖ = _
    rw [map_sub, show Q (x.F.number.P {0} (x.F.free t u)) = 0 from
      DFunLike.congr_fun (fittedSourceCellProjection_vacuum R massFloor high j v).1 (x.F.free t u), sub_zero]
  have hfield (t : ℝ) : ∀ᵐ P : Space3 ∂volume,
      G t P = A P (sourceFibrePhase c P t (toPhysicalMomentum x u P)) := by
    filter_upwards [hAction (W t), toPhysicalMomentum_free u t] with P hB hP
    exact hB.trans (congrArg (A P) hP)
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hG : Tendsto (fun t => ‖G t‖) (cocompact ℝ) (𝓝 0) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro t ht
    let w := toPhysicalMomentum x u
    have hpoint : ∀ᵐ P : Space3 ∂volume, Tendsto (fun n => ‖G (t n) P‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr fun n => hfield (t n), hA] with P hP hA'
      have h := ((sourceFibrePhase_finite_projection (c := c) ϑ P (A P) hA'.1 hA'.2.1
        hA'.2.2.2 (w P)).comp ht).norm.pow 2
      simp only [hP]
      simpa only [Function.comp_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
    have hbound (n : ℕ) : ∀ᵐ P : Space3 ∂volume, ‖‖G (t n) P‖ ^ 2‖ ≤ ‖w P‖ ^ 2 := by
      filter_upwards [hfield (t n), hA] with P hP hA'
      rw [Real.norm_of_nonneg (sq_nonneg _), hP]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have hn := ((A P).le_opNorm (sourceFibrePhase c P (t n) (w P))).trans
        (mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ hA'.1) (norm_nonneg _))
      simpa only [one_mul, (sourceFibrePhase c P (t n)).norm_map] using hn
    have hI := tendsto_integral_of_dominated_convergence (fun P => ‖w P‖ ^ 2)
      (fun n => (Lp.aestronglyMeasurable (G (t n))).norm.pow 2)
      ((Lp.memLp w).integrable_norm_pow (by norm_num)) hbound hpoint
    have hs : Tendsto (fun n => ‖G (t n)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [momentumBundle_norm_sq]
      simpa only [Pi.pow_apply, integral_zero] using hI
    change Tendsto (fun n => ‖G (t n)‖) atTop (𝓝 0)
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt
  have hQ : Tendsto (fun t => Q (x.F.free t u)) (cocompact ℝ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hG.congr hnorm)
  cases out
  · exact hQ.mono_left atBot_le_cocompact
  · exact hQ.mono_left atTop_le_cocompact

open private freeCell_mul_freeCell from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceSum
open private upperCell_wave from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal
  from QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

private theorem freeCell_free_commute (j : ℕ) (t : ℝ) (v : x.H.E) :
    cellProjection x M j (x.F.free t v) = x.F.free t (cellProjection x M j v) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [upperCell_wave (M := M) j n (x.F.free t v), upperCell_wave (M := M) j n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (cellProjection x M j v)] with k ha hb hc hd
  change x.F.wave n (x.F.free t v) k = _ at hc
  change x.F.wave n (x.F.free t (cellProjection x M j v)) k = _ at hd
  rw [ha, hc, hd, hb]
  by_cases hk : energy c k ∈ M.cell j <;> simp [hk]

private theorem fittedSource_hasSum_cells (habove : M.B ≤ high) {l : ℕ → ℕ}
    (v : ∀ j, Fin (l j) → x.H.E) (u : x.H.E) :
    HasSum (fun j => fittedSourceCellProjection R massFloor high j (v j) u)
      (fittedSourceProjection R massFloor high v u) := by
  let Q := fittedSourceProjection R massFloor high v
  let E := Ici (c.mass * M.B)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hsub : highEvent (c := c) high ⊆ E := by
    intro e he
    change c.mass * M.B ≤ e
    have h : M.B * c.mass ≤ e := (le_div_iff₀ hm).mp (habove.trans he)
    simpa only [mul_comm c.mass] using h
  have hOp : x.F.energy.P E * upperCut x high = upperCut x high := by
    change x.F.energy.P E * x.F.energy.P (highEvent (c := c) high) = _
    rw [← x.F.energy.inter _ _ measurableSet_Ici (highEvent_measurable (c := c) high),
      inter_eq_right.mpr hsub]
    rfl
  have hh := DFunLike.congr_fun (fittedSourceProjection_fixed R massFloor high v).2.2.2 u
  have hfixed : x.F.energy.P E (Q u) = Q u :=
    (congrArg (x.F.energy.P E) hh.symm).trans ((DFunLike.congr_fun hOp (Q u)).trans hh)
  have hsum := x.F.energy.add (UpperClock.cellEvent c M) (UpperClock.cellEvent_measurable c M)
    (UpperClock.cellEvent_pairwiseDisjoint c M) (Q u)
  rw [UpperClock.iUnion_cellEvent c M, hfixed] at hsum
  exact hsum.congr_fun fun j => (DFunLike.congr_fun (fittedSourceProjection_cell R massFloor high v j).1 u).symm

/-- Both signed free limits of the global fitted source projection vanish.
The upper-cell norms are dominated by the square-summable free cell
weights of the input vector. -/
theorem fittedSourceProjection_decays (habove : M.B ≤ high) {l : ℕ → ℕ}
    (v : ∀ j, Fin (l j) → x.H.E) : decaysOnFree x (fittedSourceProjection R massFloor high v) := by
  intro out u
  let P := cellProjection x M
  let Q := fittedSourceProjection R massFloor high v
  let z (t : ℝ) (j : ℕ) := fittedSourceCellProjection R massFloor high j (v j) (x.F.free t u)
  have hA (j : ℕ) : (P j).adjoint = P j := (cellProjection_selfAdjoint x M j).adjoint_eq
  have hI (j : ℕ) (w : x.H.E) : P j (P j w) = P j w :=
    DFunLike.congr_fun (cellProjection_idempotent x M j) w
  have hD ⦃i j : ℕ⦄ (h : i ≠ j) (w : x.H.E) : P i (P j w) = 0 :=
    DFunLike.congr_fun (freeCell_mul_freeCell (x := x) (M := M) h) w
  have hspace := fixedSubspaces_orthogonal P hA hD
  have hs := projection_norm_sq_summable P hA hI hD u
  have hz (t : ℝ) (j : ℕ) : P j (z t j) = z t j :=
    DFunLike.congr_fun (fittedSourceCellProjection_fixed R massFloor high j (v j)).2.2.2.2.1 _
  have hbound (t : ℝ) (j : ℕ) : ‖z t j‖ ^ 2 ≤ ‖P j u‖ ^ 2 := by
    let Qj := fittedSourceCellProjection R massFloor high j (v j)
    have h := fittedSourceCellProjection_isProjection R massFloor high j (v j)
    have hf := congrArg star (fittedSourceCellProjection_fixed R massFloor high j (v j)).2.2.2.2.1
    rw [star_mul, h.1.star_eq, (cellProjection_selfAdjoint x M j).star_eq] at hf
    have hnorm : ‖Qj‖ ≤ 1 := IsStarProjection.norm_le _ ⟨h.2, h.1⟩
    have he : z t j = Qj (P j (x.F.free t u)) := (DFunLike.congr_fun hf _).symm
    rw [he, freeCell_free_commute (M := M)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (Qj.le_opNorm _).trans ?_
    rw [free_norm]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (P j u))
  have hsq (t : ℝ) : ‖Q (x.F.free t u)‖ ^ 2 = ∑' j, ‖z t j‖ ^ 2 := by
    have hsum := fittedSource_hasSum_cells R massFloor high habove v (x.F.free t u)
    have hZ : Summable fun j => ‖z t j‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hbound t) hs
    let w j : fixedSubspace (P j) := ⟨z t j, (mem_fixedSubspace _ _).mpr (hz t j)⟩
    exact tendsto_nhds_unique_of_forall (hsum.norm.pow 2) hZ.hasSum (fun s => hspace.norm_sum w s)
  have hf (j : ℕ) : Tendsto (fun t => ‖z t j‖ ^ 2) (if out then atTop else atBot) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((fittedSourceCellProjection_decays R massFloor high j (v j) out u).norm.pow 2)
  have hlim := tendsto_tsum_of_dominated_convergence hs hf
    (Eventually.of_forall fun t j => by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hbound t j)
  have hl := hlim.congr fun t => (hsq t).symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [tsum_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hl.sqrt

end QG.Scalar.Scattering.AnnularFrame
