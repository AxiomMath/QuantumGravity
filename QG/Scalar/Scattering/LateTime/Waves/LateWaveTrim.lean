import QG.Scalar.Scattering.LateTime.Waves.LateWave
import QG.Scalar.Scattering.LateTime.Angles.LatePairMask
import QG.Scalar.Scattering.LateTime.Waves.LateMassStrip
import QG.Scalar.Scattering.Radial.OccupationRadialSector

/-! Remove the small-mass part of every active list at once. This is a
norm approximation on the actual Fock space, before applying any
singular radial transform. The mask is symmetric in all slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private lintegral_sector_norm_sq_eq_diag from QG.Scalar.Scattering.Radial.OccupationRadialSector

variable {c : Constants} {x : Realized c} {n L : ℕ} {E D δ : ℝ}

private def trimWave (δ : ℝ) (U : Sector n) : Sector n :=
  fun k i => latePairMask δ k • U k i

private theorem trimWave_valid {U : Sector n} (h : SymmetricSector U) (hδ : 0 < δ) :
    SymmetricSector (trimWave δ U) := by
  obtain ⟨_,_,hM⟩ := latePairMask_jet n
  refine ⟨fun i => ?_,fun σ => ?_,?_⟩
  · refine (h.1 i).norm.mono'
      ((hM δ hδ).1.continuous.aestronglyMeasurable.smul (h.1 i).aestronglyMeasurable) ?_
    refine .of_forall fun k => ?_
    have hB := (latePairMask_spec hδ k).1
    rw [trimWave,norm_smul,Real.norm_of_nonneg hB.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hB.2
  · filter_upwards [h.2.1 σ] with k hk i
    rw [trimWave,trimWave,latePairMask_perm,hk]
  · filter_upwards [h.2.2] with k hk i j
    simp only [trimWave, Complex.real_smul]
    exact Boson.screen_smul (latePairMask δ k : ℂ) (hk i j)

private theorem trimWave_jet (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      ∀ {U : Sector n} {E D : ℝ}, 0 ≤ D → LateWaveJet c U E 0 D →
        LateWaveJet c (trimWave δ U) E δ (K * D/δ^2) := by
  obtain ⟨C,hC,hM⟩ := latePairMask_jet n
  refine ⟨1+C,by positivity,?_⟩
  intro δ hδ U E D hD h
  obtain ⟨hs,hj⟩ := hM δ hδ.1
  have hwide : D ≤ (1+C)*D/δ^2 := by
    rw [add_mul,one_mul,add_div]
    exact (le_div_self hD (pow_pos hδ.1 2) (pow_le_one₀ hδ.1.le hδ.2)).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨fun i => hs.smul (h.smooth i),fun k hk => ?_,fun k i => ?_,fun k i => ?_⟩
  · have hu : U k ≠ 0 := fun hz => hk (by funext i; simp [trimWave,hz])
    have hm : latePairMask δ k ≠ 0 := fun hz => hk (by funext i; simp [trimWave,hz])
    exact ⟨(h.support k hu).1,(h.support k hu).2.1,(latePairMask_spec hδ.1 k).2.1 hm⟩
  · have hm := (latePairMask_spec hδ.1 k).1
    rw [trimWave,norm_smul,Real.norm_of_nonneg hm.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans ((h.size k i).trans hwide)
  · have hm := (latePairMask_spec hδ.1 k).1
    unfold trimWave
    rw [fderiv_fun_smul (hs.differentiable (by norm_num) k)
      ((h.smooth i).differentiable (by norm_num) k)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hm.1, ContinuousLinearMap.norm_smulRight_apply]
    have h₁ := (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans (h.jet k i)
    by_cases hk : U k = 0
    · rw [hk,Pi.zero_apply,norm_zero,mul_zero,add_zero]
      exact h₁.trans hwide
    refine (add_le_add h₁ (mul_le_mul (hj k (h.support k hk).1) (h.size k i)
      (norm_nonneg _) (by positivity))).trans ?_
    rw [add_mul,one_mul,add_div,div_mul_eq_mul_div]
    exact add_le_add (le_div_self hD (pow_pos hδ.1 _) (pow_le_one₀ hδ.1.le hδ.2)) le_rfl

private theorem trimWave_error (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
    ∀ {U V : Sector n} {E D : ℝ}, LateWaveJet c U E 0 D → SymmetricSector V →
      V =ᵐ[volume] U - trimWave (ε^4) U → (sectorInner V V).re ≤ K * (D*ε)^2 := by
  obtain ⟨C,hC,hvol⟩ := late_mass_strip n
  let N := (Fintype.card (Spins n) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N*C,mul_nonneg hN hC,?_⟩
  intro ε hε U V E D hU hV he
  have hδ : 0 < ε^4 := pow_pos hε.1 _
  let S := {k : Shell n | ‖k‖ ≤ 1 ∧ ∃ i j, i ≠ j ∧
    invariantMass (nullVec (k i) + nullVec (k j)) ≤ 2 * ε^4}
  have hS : volume S ≤ ENNReal.ofReal (C * ε^2) := by
    simpa only [S,← pow_mul] using hvol (ε^2) ⟨pow_pos hε.1 _,pow_le_one₀ hε.1.le hε.2⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ N*C * (D*ε)^2)).mp
  rw [← lintegral_sector_norm_sq_eq_diag hV.1]
  calc
    _ ≤ ∫⁻ k, S.indicator (fun _ => ENNReal.ofReal (N * D^2)) k := by
      refine lintegral_mono_ae ?_
      filter_upwards [he] with k hk
      rw [hk]
      by_cases hs : k ∈ S
      · rw [indicator_of_mem hs]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ∑ _i : Spins n, D^2 := by
            refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            have hm := (latePairMask_spec hδ k).1
            change ‖U k i - latePairMask (ε^4) k • U k i‖ ≤ D
            rw [show U k i - latePairMask (ε^4) k • U k i =
              (1 - latePairMask (ε^4) k) • U k i by rw [sub_smul,one_smul], norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hm.2)]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (sub_le_self _ hm.1)).trans (hU.size k i)
          _ = N * D^2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,N]
      · rw [indicator_of_notMem hs]
        by_cases hu : U k = 0
        · simp [trimWave,hu]
        have hm : latePairMask (ε^4) k = 1 := (latePairMask_spec hδ k).2.2
          fun i j hij => le_of_not_ge fun h => hs ⟨(hU.support _ hu).1,i,j,hij,h⟩
        simp [trimWave,hm]
    _ ≤ ENNReal.ofReal (N * D^2) * volume S := lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal (N * D^2) * ENNReal.ofReal (C * ε^2) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- For any finite occupation cutoff, an ε norm loss suffices for
a simultaneous ε⁴ mass floor, with eight inverse powers in the jet. -/
theorem late_wave_trim (x : Realized c) (L : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {E D ε : ℝ}, 0 ≤ D → ε ∈ Ioc (0 : ℝ) 1 →
      ∀ {u : x.H.E}, LateWave x L E 0 D u →
        ∃ v, ‖u-v‖ ≤ K*D*ε ∧ LateWave x L E (ε^4) (K*D/ε^8) v := by
  choose A hA hj using trimWave_jet (c := c)
  choose C hC he using trimWave_error (c := c)
  let I := Finset.range (L+1)
  let B := ∑ n ∈ I, C n
  have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => hC n
  let K := (∑ n ∈ I, A n) + Real.sqrt B
  have h₁ : Real.sqrt B ≤ K := le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => hA n)
  have hK := (Real.sqrt_nonneg _).trans h₁
  refine ⟨K,hK,?_⟩
  intro E D ε hD hε u hu
  let g (n : ℕ) := trimWave (ε^4) (x.F.wave n u)
  have hz (n : ℕ) (hn : L < n) : g n =ᵐ[volume] 0 := by
    filter_upwards [(finiteCount_iff _ _).mp hu.1 n hn] with k hk
    funext i
    simp [g,trimWave,hk]
  have hs : Summable (fun n => (sectorInner (g n) (g n)).re) := by
    refine summable_of_ne_finset_zero (s := I) fun n hn => ?_
    have hn' : L < n := by simpa [I] using hn
    rw [Boson.sectorInner_congr (hz n hn') (hz n hn')]
    simp [sectorInner]
  obtain ⟨v,hv⟩ := x.F.full g (fun n => trimWave_valid (x.F.valid n _) (pow_pos hε.1 4)) hs
  have hvc := (finiteCount_iff L v).mpr (fun n hn => (hv n).trans (hz n hn))
  have hw (n : ℕ) (hn : n ≤ L) : ∃ U, LateWaveJet c U E 0 D ∧
      x.F.wave n u =ᵐ[volume] U ∧ x.F.wave n v =ᵐ[volume] trimWave (ε^4) U := by
    obtain ⟨U,heq,hj'⟩ := hu.2 n hn
    refine ⟨U,hj',heq,(hv n).trans ?_⟩
    filter_upwards [heq] with k hk
    funext i
    simp only [g,trimWave,hk]
  refine ⟨v,?_,hvc,fun n hn => ?_⟩
  · have hc : finiteCount x L (u-v) := by
      rw [finiteCount,map_sub,hu.1,hvc]
    have hsq : ‖u-v‖^2 ≤ B * (D*ε)^2 := by
      rw [← (fock_sector_diagonal_hasSum x.F _).tsum_eq,tsum_eq_sum (s := I)]
      · unfold B
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨U,hj',hu',hv'⟩ := hw n (by simpa [I] using hn)
        exact he n hε hj' (x.F.valid n _) ((fock_wave_sub x.F n _ _).trans (hu'.sub hv'))
      · intro n hn
        have h := (finiteCount_iff L _).mp hc n (by simpa [I] using hn)
        rw [Boson.sectorInner_congr h h]
        simp [sectorInner]
    have hp := hε.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hD) hp.le)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_assoc,mul_pow,Real.sq_sqrt hB]
  · obtain ⟨U,hj',_,hv'⟩ := hw n hn
    have hAn : A n ≤ K := (Finset.single_le_sum (f := A) (fun i _ => hA i)
      (show n ∈ I by simpa [I] using hn)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have h := hj n (show ε^4 ∈ Ioc (0 : ℝ) 1 from
      ⟨pow_pos hε.1 _,pow_le_one₀ hε.1.le hε.2⟩) hD hj'
    refine ⟨_,hv',h.mono le_rfl le_rfl ?_⟩
    rw [← pow_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAn hD) (by positivity [hε.1])

end QG.Scalar.Scattering
