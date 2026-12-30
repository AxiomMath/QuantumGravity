import QG.Scalar.Integration.Propagation.RegisteredSpatialShell
import QG.Boson.Free
import QG.Spectral.Powers

/-! The spatial pair image on the completed number graph. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral
open private spatialShell spatialShell_positive spatialShell_particleCut
  from QG.Scalar.Fields.Occupation.SpatialBlocks

set_option autoImplicit false

variable {H : Hilbert}

def SpatialImage (S : Sectors H) (c : Constants) (j : ℕ) (v w : H.E) : Prop :=
  ∀ N, particleCut S N w = spatialPairBlock S c j N v

private def spatialNumberSlice (S : Sectors H) (n : ℕ) : Op H :=
  (ShellObservable.number.spectral S).P {(n : ℝ)}

private theorem spatialNumberSlice_wave (S : Sectors H) (n k : ℕ) (v : H.E) :
    S.wave k (spatialNumberSlice S n v) =ᵐ[volume]
      (if k = n then S.wave k v else 0) :=
  ((ShellObservable.number).spectral_event S {(n : ℝ)}
    (measurableSet_singleton _) k v).mono fun p hp =>
      hp.trans (by
        by_cases h : k = n <;> simp [ShellObservable.number, h])

private theorem spatialSector_parseval (S : Sectors H) (v : H.E) :
    HasSum (fun n => (sectorInner (S.wave n v) (S.wave n v)).re) (‖v‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact Complex.hasSum_re (S.inner v v)

private theorem spatialNumberSlice_norm_sq (S : Sectors H) (n : ℕ) (v : H.E) :
    ‖spatialNumberSlice S n v‖ ^ 2 = (sectorInner (S.wave n v) (S.wave n v)).re := by
  have h := (spatialSector_parseval S (spatialNumberSlice S n v)).tsum_eq
  rw [tsum_eq_single n] at h
  · have hn := spatialNumberSlice_wave S n n v
    rw [ite_eq_left rfl] at hn
    exact h.symm.trans (congrArg Complex.re (sectorInner_congr hn hn))
  · intro k hk
    have hzero := spatialNumberSlice_wave S n k v
    rw [ite_eq_right hk] at hzero
    rw [sectorInner_congr hzero hzero]
    simp [sectorInner]

private theorem spatialShell_cut_apply (S : Sectors H) (c : Constants) (j N n : ℕ) (v : H.E) :
    particleCut S N (spatialShell S c j n v) =
      if n ≤ N then spatialShell S c j n v else 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (spatialShell_particleCut S c j N n)
  change ((spatialShell S c j n).comp (particleCut S N)).adjoint = _ at h
  rw [ContinuousLinearMap.adjoint_comp, (particleCut_star S N).adjoint_eq,
    (spatialShell_positive S c j n).isSelfAdjoint.adjoint_eq] at h
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn, (spatialShell_positive S c j n).isSelfAdjoint.adjoint_eq] at h
    rw [ite_eq_left hn]
    exact DFunLike.congr_fun h v
  · rw [ite_eq_right hn, map_zero] at h
    rw [ite_eq_right hn]
    exact DFunLike.congr_fun h v

private theorem spatialShell_wave_other (S : Sectors H) (c : Constants) (j n k : ℕ)
    (v : H.E) (hk : k ≠ n) : S.wave k (spatialShell S c j n v) =ᵐ[volume] 0 := by
  by_cases h : k ≤ n
  · have hw := particleCut_wave S k k (spatialShell S c j n v)
    rw [ite_eq_left le_rfl, spatialShell_cut_apply, ite_eq_right (by omega : ¬ n ≤ k)] at hw
    exact hw.symm.trans (wave_zero S k)
  · have hw := particleCut_wave S n k (spatialShell S c j n v)
    rw [ite_eq_right h, spatialShell_cut_apply, ite_eq_left le_rfl] at hw
    exact hw

private theorem spatialShell_numberSlice (S : Sectors H) (c : Constants) (j n : ℕ) :
    (spatialNumberSlice S n).comp (spatialShell S c j n) = spatialShell S c j n ∧
      (spatialShell S c j n).comp (spatialNumberSlice S n) = spatialShell S c j n := by
  have hLeft : (spatialNumberSlice S n).comp (spatialShell S c j n) = spatialShell S c j n := by
    ext x : 1
    rw [ContinuousLinearMap.comp_apply]
    apply S.ext
    intro k
    have hw := spatialNumberSlice_wave S n k (spatialShell S c j n x)
    by_cases hk : k = n
    · simpa only [ite_eq_left hk] using hw
    · rw [ite_eq_right hk] at hw
      exact hw.trans (spatialShell_wave_other S c j n k x hk).symm
  have hSym : (spatialNumberSlice S n).adjoint = spatialNumberSlice S n :=
    (ShellObservable.number.spectral S).symm _ (measurableSet_singleton _)
  have hRight := congrArg ContinuousLinearMap.adjoint hLeft
  rw [ContinuousLinearMap.adjoint_comp, hSym,
    (spatialShell_positive S c j n).isSelfAdjoint.adjoint_eq] at hRight
  exact ⟨hLeft, hRight⟩

private theorem spatialPairBlock_wave (S : Sectors H) (c : Constants) (j N k : ℕ) (v : H.E) :
    S.wave k (spatialPairBlock S c j N v) =ᵐ[volume]
      if k ≤ N then S.wave k (spatialShell S c j k v) else 0 := by
  rw [spatialPairBlock, sum_apply]
  refine (wave_sum S _ _ k).trans ?_
  have h := eventuallyEq_sum (s := Finset.range (N+1))
    (f := fun i => S.wave k (spatialShell S c j i v))
    (g := fun i => if i = k then S.wave k (spatialShell S c j k v) else 0)
    (fun i _ => by
      by_cases hi : i = k
      · subst i
        rw [ite_eq_left rfl]
      · rw [ite_eq_right hi]
        exact spatialShell_wave_other S c j i k v (Ne.symm hi))
  simpa only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff] using h

/-- The spatial pair image loses two orders of the shifted number graph,
with the same scale factor as the individual occupation shell bound. -/
theorem spatial_image (S : Sectors H) (c : Constants) (j m : ℕ) {v t : H.E}
    (hv : Graph ((S.fock c.hbar).number.power (m + 2 : ℕ)) v t) :
    ∃ y z : H.E, SpatialImage S c j v y ∧
      Graph ((S.fock c.hbar).number.power m) y z ∧
      ‖z‖ ≤ (r j)^(-4 + 2/100 : ℝ) * ‖t‖ := by
  let K := (r j)^(-4 + 2/100 : ℝ)
  have hK : 0 ≤ K := by unfold K r; positivity
  let b (n : ℕ) : ℝ := (1 + (n : ℝ)) ^ m
  have hb (n : ℕ) : 1 ≤ b n := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))
  let F (n : ℕ) := spatialShell S c j n v
  let G (n : ℕ) := ((b n : ℝ) : ℂ) • F n
  let Q := spatialNumberSlice S
  have ht := (S.number_graph (powerMeas ((m + 2 : ℕ) : ℝ)) v t).mp hv
  have hT (n : ℕ) : Q n t = (((b n * (1 + (n : ℝ)) ^ 2 : ℝ) : ℂ)) • Q n v := by
    apply S.ext
    intro k
    let a : ℂ := (b n * (1 + (n : ℝ)) ^ 2 : ℝ)
    have he : powerSymbol ((m + 2 : ℕ) : ℝ) n = a := by
      rw [powerSymbol, Real.rpow_natCast, pow_add]
    filter_upwards [spatialNumberSlice_wave S n k t, spatialNumberSlice_wave S n k v,
      S.wave_smul k a (Q n v), ht k] with p hqt hqv hs hp
    change S.wave k (Q n t) p = S.wave k (a • Q n v) p
    rw [hqt, hs, Pi.smul_apply, hqv]
    by_cases hk : k = n
    · subst k
      rw [ite_eq_left (rfl : n = n), ite_eq_left (rfl : n = n), hp, he]
    · simp [hk]
  have hF (n : ℕ) : Q n (F n) = F n :=
    DFunLike.congr_fun (spatialShell_numberSlice S c j n).1 v
  have hG (n : ℕ) : Q n (G n) = G n := by simp only [G, map_smul, hF]
  have hFNorm (n : ℕ) : ‖F n‖ ≤ K * (n : ℝ)^2 * ‖Q n v‖ := by
    change ‖spatialShell S c j n v‖ ≤ _
    rw [← show spatialShell S c j n (Q n v) = spatialShell S c j n v from
      DFunLike.congr_fun (spatialShell_numberSlice S c j n).2 v]
    exact ((spatialShell S c j n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (spatial_shell_norm S c j n) (norm_nonneg _))
  have hGNorm (n : ℕ) : ‖G n‖ ≤ K * ‖Q n t‖ := by
    dsimp only [G]
    rw [hT, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (hb n)), Real.norm_of_nonneg (by positivity)]
    have hn : (n : ℝ)^2 ≤ (1 + (n : ℝ))^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_left zero_le_one) 2
    calc
      _ ≤ b n * (K * (n : ℝ)^2 * ‖Q n v‖) :=
        mul_le_mul_of_nonneg_left (hFNorm n) (zero_le_one.trans (hb n))
      _ = K * (b n * (n : ℝ)^2 * ‖Q n v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (zero_le_one.trans (hb n)))
          (norm_nonneg _)) hK
  have hSmall (n : ℕ) : ‖F n‖ ≤ ‖G n‖ := by
    dsimp only [G]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hb n))]
    exact le_mul_of_one_le_left (norm_nonneg _) (hb n)
  have hSum : HasSum (fun n => ‖Q n t‖^2) (‖t‖^2) :=
    (spatialSector_parseval S t).congr_fun fun n => spatialNumberSlice_norm_sq S n t
  have hGF (n : ℕ) :
      (sectorInner (S.wave n (G n)) (S.wave n (G n))).re = ‖G n‖^2 := by
    rw [← spatialNumberSlice_norm_sq, hG]
  have hFF (n : ℕ) :
      (sectorInner (S.wave n (F n)) (S.wave n (F n))).re = ‖F n‖^2 := by
    rw [← spatialNumberSlice_norm_sq, hF]
  have hSq (n : ℕ) : ‖G n‖^2 ≤ K^2 * ‖Q n t‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hGNorm n) 2).trans_eq (mul_pow _ _ _)
  have hMajor := hSum.mul_left (K^2)
  have hGS : Summable (fun n => (sectorInner (S.wave n (G n)) (S.wave n (G n))).re) := by
    simp_rw [hGF]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hSq hMajor.summable
  have hFS : Summable (fun n => (sectorInner (S.wave n (F n)) (S.wave n (F n))).re) := by
    have hGN := hGS
    simp_rw [hGF] at hGN
    simp_rw [hFF]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => pow_le_pow_left₀ (norm_nonneg _) (hSmall n) 2) hGN
  obtain ⟨y, hy⟩ := S.full (fun n => S.wave n (F n)) (fun n => S.valid n (F n)) hFS
  obtain ⟨z, hz⟩ := S.full (fun n => S.wave n (G n)) (fun n => S.valid n (G n)) hGS
  refine ⟨y, z, ?_, ?_, ?_⟩
  · intro N
    apply S.ext
    intro n
    refine (particleCut_wave S N n y).trans
      (EventuallyEq.trans ?_ (spatialPairBlock_wave S c j N n v).symm)
    by_cases hn : n ≤ N
    · simpa only [ite_eq_left hn] using hy n
    · simpa only [ite_eq_right hn] using (EventuallyEq.rfl : (0 : Sector n) =ᵐ[volume] 0)
  · apply (S.number_graph (powerMeas m) y z).mpr
    intro n
    have hSymbol : powerSymbol m n = ((b n : ℝ) : ℂ) := by rw [powerSymbol, Real.rpow_natCast]
    filter_upwards [hy n, hz n, S.wave_smul n ((b n : ℝ) : ℂ) (F n)] with p hpy hpz hps
    rw [hSymbol, hpy, hpz]
    exact hps
  · have hZ : HasSum (fun n => ‖G n‖^2) (‖z‖^2) :=
      (spatialSector_parseval S z).congr_fun fun n =>
        ((congrArg Complex.re (sectorInner_congr (hz n) (hz n))).trans (hGF n)).symm
    have hPrice := hZ.summable.tsum_le_tsum hSq hMajor.summable
    rw [hZ.tsum_eq, hMajor.tsum_eq, ← mul_pow] at hPrice
    exact le_of_sq_le_sq hPrice (mul_nonneg hK (norm_nonneg _))

variable {S : Sectors H} {c : Constants} {j : ℕ}

theorem spatialImage_unique {v x y : H.E} (hx : SpatialImage S c j v x)
    (hy : SpatialImage S c j v y) : x = y :=
  tendsto_nhds_unique (particleCut_strong S x)
    ((particleCut_strong S y).congr fun N => (hy N).trans (hx N).symm)

theorem spatialImage_add {u v x y : H.E} (hu : SpatialImage S c j u x)
    (hv : SpatialImage S c j v y) : SpatialImage S c j (u + v) (x + y) := by
  intro N
  rw [map_add, map_add, hu N, hv N]

theorem spatialImage_smul (a : ℂ) {v y : H.E} (h : SpatialImage S c j v y) :
    SpatialImage S c j (a • v) (a • y) := by
  intro N
  rw [map_smul, map_smul, h N]

/-- The completed spatial image relation is symmetric on its whole domain. -/
theorem spatialImage_symmetric {u v x y : H.E} (hu : SpatialImage S c j u x)
    (hv : SpatialImage S c j v y) : ⟪u, y⟫_ℂ = ⟪x, v⟫_ℂ := by
  have hLeft := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (particleCut_strong S y)
  have hRight := (particleCut_strong S x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  apply tendsto_nhds_unique hLeft
  apply hRight.congr
  intro N
  rw [hu N, hv N]
  exact (spatialPairBlock_positive S c j N).isSelfAdjoint.isSymmetric u v

end QG.Scalar.Integration.RegisteredQuiet
