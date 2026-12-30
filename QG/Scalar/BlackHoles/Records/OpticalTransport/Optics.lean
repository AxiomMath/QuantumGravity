import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureEigen
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
import QG.Spectral.Diagonal

/-! The driven aperture compressed to its complete threshold eigenspace. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory Filter Set

variable {d : Mesh} {R : ℝ}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

private def positiveBandSubmodule : Submodule ℂ Wave where
  carrier := {f | positiveBand f}
  zero_mem' := ⟨fun _ => contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun hf hg =>
    ⟨fun m => (hf.1 m).add (hg.1 m), hf.2.1.add hg.2.1,
      (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := fun c f hf =>
    ⟨fun m => (hf.1 m).const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ : ℝ => c) f).trans hf.2.2⟩

private theorem drivenOptics_nonempty (a : Aperture d R) (hR : 0 < R) :
    Nonempty (Optics a) := by
  obtain ⟨n, f, horth, heigen, hspan⟩ := aperture_eigenfamily a
  choose r hr heq using heigen
  have hpoint (j : Fin n) :
      aperture a (f j) =ᵐ[volume] (r j : ℂ) • (f j : Wave) := by
    rw [show (r j : ℂ) • (f j : Wave) = r j • (f j : Wave) from
      algebraMap_smul ℂ (r j) (f j : Wave)]
    have h := apertureOperator_apply_ae a hR (f j)
    rw [heq j] at h
    exact h.symm.trans (Lp.coeFn_smul (r j) (f j))
  have hrep (j : Fin n) : ∃ g : Wave, g =ᵐ[volume] (f j : Wave) ∧
      positiveBand g ∧ aperture a g = (r j : ℂ) • g :=
    aperture_eigen_positiveBand a hR (Lp.memLp (f j))
      (Complex.ofReal_ne_zero.mpr (by linarith [hr j])) (hpoint j)
  choose g hg using hrep
  let V : (Dits n).E →ₗ[ℂ] Wave :=
    (Fintype.linearCombination ℂ g).comp (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  have hV (u : (Dits n).E) : V u = ∑ j, u j • g j := rfl
  have hband (u : (Dits n).E) : positiveBand (V u) := by
    change V u ∈ positiveBandSubmodule
    rw [hV]
    exact positiveBandSubmodule.sum_mem fun j _ =>
      positiveBandSubmodule.smul_mem (u j) (hg j).2.1
  have hket (j : Fin n) : V (ket j) = g j := by
    rw [ket, EuclideanSpace.basisFun_apply]
    change Fintype.linearCombination ℂ g (Pi.single j 1) = g j
    simp
  let L (u : (Dits n).E) : WaveL2 := ∑ j, u j • f j
  have hL (u : (Dits n).E) : (L u : Wave) =ᵐ[volume] V u := by
    rw [hV]
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ =>
      (Lp.coeFn_smul (u j) (f j)).trans (by
        filter_upwards [(hg j).1] with k hk
        exact congrArg (fun z : ℂ => u j • z) hk.symm))
  have hunit (u v : (Dits n).E) : waveGram (V u) (V v) = ⟪u, v⟫_ℂ := by
    calc
      _ = ⟪L u, L v⟫_ℂ := by
        rw [L2.inner_def, waveGram, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · apply integral_congr_ae
          filter_upwards [hL u, hL v] with k hu hv
          rw [RCLike.inner_apply', hu, hv]
        · intro k hk
          rw [image_eq_zero_of_notMem_tsupport (fun hs => hk ((hband v).2.2 hs)), mul_zero]
      _ = _ := by
        rw [show ⟪L u, L v⟫_ℂ = ∑ j, conj (u j) * v j from horth.inner_sum _ _ _]
        simp only [PiLp.inner_apply, RCLike.inner_apply']
  obtain ⟨H, Z, hZ, hforms⟩ := optical_forms a hR V hband
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hZ
  have hn : Module.finrank ℂ (Dits n).E = n := finrank_euclideanSpace_fin
  let b : HilbertBasis (Fin n) ℂ (Dits n).E := (hsym.eigenvectorBasis hn).toHilbertBasis
  let e : Fin n → ℝ := hsym.eigenvalues hn
  refine ⟨{ n := n
            V := V
            unit := fun u v => ⟨hunit u v, hband u⟩
            eigen := ?_
            all := ?_
            H := H
            Z := QG.Spectral.basisSpectrum b e
            forms := ?_ }⟩
  · intro j
    refine ⟨r j, hr j, ?_⟩
    rw [hket, (hg j).2.2]
    exact ae_of_all _ (congrFun (algebraMap_smul ℂ (r j) (g j)))
  · intro w hw q hq he
    have hToLp : ((hw.toLp w : WaveL2) : Wave) =ᵐ[volume] w := hw.coeFn_toLp
    have hap := apertureOperator_apply_ae a hR (hw.toLp w)
    rw [aperture_congr_ae a hToLp] at hap
    have heqLp : apertureOperator a (hw.toLp w) = q • hw.toLp w := by
      apply Lp.ext
      exact hap.trans (he.trans ((Lp.coeFn_smul q (hw.toLp w)).trans (by
        filter_upwards [hToLp] with k hk
        exact congrArg (fun z : ℂ => q • z) hk)).symm)
    obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hspan (hw.toLp w) q hq heqLp)
    let u : (Dits n).E := WithLp.toLp 2 coeff
    have hLu : L u = hw.toLp w := hcoeff
    refine ⟨u, (hL u).symm.trans ?_⟩
    rw [hLu]
    exact hToLp
  · intro u v
    refine ⟨(hforms u v).1, Z v, (QG.Spectral.basisOperator b e v (Z v)).mpr ?_,
      (hforms u v).2⟩
    intro j
    have hj : Z (b j) = (e j : ℂ) • b j := by
      simpa only [b, e, OrthonormalBasis.coe_toHilbertBasis, ContinuousLinearMap.coe_coe,
        RCLike.ofReal_eq_complex_ofReal]
        using hsym.apply_eigenvectorBasis hn j
    have hinner : ⟪Z (b j), v⟫_ℂ = ⟪b j, Z v⟫_ℂ := hsym (b j) v
    rw [b.repr_apply_apply, b.repr_apply_apply, ← hinner, hj, inner_smul_left,
      Complex.conj_ofReal]

/-- The positive-band aperture modes at eigenvalues at least one half,
with their energy and optical transport forms. -/
def drivenOptics (a : Aperture d R) (hR : 0 < R) : Optics a :=
  Classical.choice (drivenOptics_nonempty a hR)


end QG.Scalar.Records
