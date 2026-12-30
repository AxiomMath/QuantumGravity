import QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
import QG.Scalar.Scattering.Collision.Occupation.Triple

/-! Cubic lab-energy control of the width-one ordinary lift at valence six. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

private theorem fastSix_lift_zero {c : Constants} {x : Realized c} {r s : ℕ}
    (B : RadialForms.Pairing r s) (u v : x.H.E) :
    RadialForms.lifted x B 0 u v = B (invariant c (x.F.wave r u)) (invariant c (x.F.wave s v)) := by
  have hCoeff : RadialForms.coefficient r s 0 = 1 := by
    simp only [RadialForms.coefficient, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact div_self (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [RadialForms.lifted, hCoeff, Complex.ofReal_one, one_mul]
  rw [Fintype.sum_eq_single (Fin.elim0 : Spins 0) (fun _ hi => (hi (Subsingleton.elim _ _)).elim),
    Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0), integral_dirac]
  simp only [spectator, append_empty, Nat.add_zero]

private theorem fastSix_invariant_support {c : Constants} {x : Realized c} {D : ℝ}
    (r : ℕ) (u : x.H.E) (hu : boundedEnergy x D u) :
    ∀ᵐ k : Shell r ∂volume, D < (total k).1 → invariant c (x.F.wave r u) k = 0 := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae ((boundedEnergy_iff D u).mp hu r)] with k hk hD
  have he : freeTotal c.hbar (c.hbar⁻¹ • k) = total k := by
    rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne']
  rw [he] at hk
  funext i
  simp only [invariant, hk hD, Pi.zero_apply, mul_zero]

private theorem fastSix_entry_cut {c : Constants} {x : Realized c} {r s : ℕ}
    (p : Packets x) (D : ℝ) (K : BlockLaw) (u : Sector r) (v : Sector s)
    (h : ∀ᵐ z ∂p.measure r s, D < (total z.1).1 → u z.1 = 0 ∨ v z.2 = 0) :
    RadialForms.entry p (activeEnergyCut D K r s) u v = RadialForms.entry p (K r s) u v := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  by_cases he : (total z.1).1 ≤ D
  · simp only [contraction, activeEnergyCut, ite_eq_left he]
  · rcases hz (lt_of_not_ge he) with hl | hr
    · simp [contraction, activeEnergyCut, he, hl]
    · simp [contraction, activeEnergyCut, he, hr]

private theorem fastSix_wave_norms {c : Constants} {x : Realized c}
    (ϑ : Cutoff) (a : ℕ) (u : x.H.E) :
    let U := invariant c (x.F.wave (2+a) u)
    let T := LogMass.transform ϑ (some 1) U
    (∀ i, MemLp (fun k => cartesian c U k i) 2 volume) ∧
      (∀ i, MemLp (fun k => cartesian c T k i) 2 volume) ∧
      normSector (cartesian c U) ≤ ‖u‖ ∧
      normSector (cartesian c T) ≤ occupationRadialBound ϑ * ‖u‖ := by
  intro U T
  have hw : WidthValid (some 1) := ⟨zero_lt_one, le_rfl⟩
  have hOrd := ordered_cartesian_invariant_fock_wave c x.F a u
  have hWave : Ordered (x.F.wave (2+a) u) := ⟨(x.F.valid _ u).1, (x.F.valid _ u).2.2⟩
  have hCart := ae_cartesian_invariant c (x.F.wave (2+a) u)
  have hΛ := occupationRadialBound_nonneg ϑ
  refine ⟨hOrd.1, (occupationRadialTransform_memLp_norm c ϑ hw hOrd).1, ?_, ?_⟩
  · unfold normSector
    rw [Boson.sectorInner_congr hCart hCart]
    exact (Real.sqrt_le_sqrt (sectorInner_le_norm x (2+a) u)).trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  · unfold normSector
    have hdiag := occupationCartesianRadialTransform_diag_le c ϑ hw hWave
    exact (Real.sqrt_le_sqrt (hdiag.trans
      (mul_le_mul_of_nonneg_left (sectorInner_le_norm x (2+a) u) (sq_nonneg _)))).trans_eq
      (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hΛ (norm_nonneg _))])

private theorem fastSix_balanced_price (c : Constants) (a b : ℕ) (h : a+b = 2) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (A : CollisionData) {D : ℝ}, 0 < D → c.vertex * D ≤ 1 →
      let M := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+a) (2+b)
      (∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M z.1 z.2 i j)) ∧
      ∀ k l, total k = total l → ∀ i j,
        ‖M k l i j‖ * invariantMass (total k)^(a+b) ≤ J * D^3 := by
  obtain ⟨K, hK, hBound⟩ := exists_norm_ordinaryBlock_bound (2+a) (2+b) (by omega) (by omega)
  let L : ℝ := Real.exp 1 * (Nat.factorial 24 : ℝ)
  have hL : 0 ≤ L := mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  let J := K * L * c.vertex^3
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg hK hL) (pow_nonneg (vertex_pos c).le _)
  refine ⟨J, hJ, ?_⟩
  intro A D hD hD₁ M
  have hJD : 0 ≤ J * D^3 := mul_nonneg hJ (pow_nonneg hD.le _)
  constructor
  · intro i j
    have he : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
      unfold total nullVec
      exact measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite he (measurable_ordinaryBlock A c i j) measurable_const
  · intro k l hkl i j
    by_cases hE : (total k).1 ≤ D
    · by_cases hW : ordinaryWindow A c k l = 0
      · simpa [M, activeEnergyCut, hE, ordinaryBlock, hW] using hJD
      let m := invariantMass (total k)
      let z := c.vertex * m
      have hm : 0 < m := ordinaryWindow_mass_pos A c (by omega) (by omega) k l hW
      have hz : 0 < z := mul_pos (vertex_pos c) hm
      have hzD : z ≤ c.vertex * D := mul_le_mul_of_nonneg_left
        ((mass_le_lab_energy _ (ordinary_total_future_of_mass_pos k hm)).trans hE)
        (vertex_pos c).le
      have hz₁ : z ≤ 1 := hzD.trans hD₁
      have hlog : 0 ≤ Real.log (1/z) := Real.log_nonneg
        ((le_div_iff₀ hz).2 (by simpa only [one_mul] using hz₁))
      have hmax : max 1 (1 + Real.log (1/z)) = 1 + Real.log (1/z) :=
        max_eq_right (le_add_of_nonneg_right hlog)
      have hval : 2+a+(2+b) = 6 := by omega
      have hraw : ‖ordinaryBlock A c k l i j‖ ≤
          K * c.vertex^4 * m^2 * (1 + Real.log (1/z))^24 := by
        rw [← hmax]
        simpa only [hval, Nat.reduceSub, Nat.reduceMul] using hBound A c k l i j hkl
      have hsmall : z * (1 + Real.log (1/z))^24 ≤ L := by
        simpa only [L, Real.rpow_one, Real.one_rpow, Real.log_one, abs_zero,
          add_zero, one_pow, mul_one, div_one] using
          rpow_log_mass_le (α := 1) (U := 1) zero_lt_one hz hz₁ le_rfl 24
      simp only [M, activeEnergyCut, ite_eq_left hE, h]
      change ‖ordinaryBlock A c k l i j‖ * m^2 ≤ J * D^3
      calc
        _ ≤ (K * c.vertex^4 * m^2 * (1 + Real.log (1/z))^24) * m^2 :=
          mul_le_mul_of_nonneg_right hraw (sq_nonneg _)
        _ = (K * (z * (1 + Real.log (1/z))^24)) * z^3 := by dsimp only [z]; ring
        _ ≤ (K * L) * (c.vertex * D)^3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsmall hK) (pow_le_pow_left₀ hz.le hzD 3)
            (pow_nonneg hz.le _) (mul_nonneg hK hL)
        _ = J * D^3 := by dsimp only [J]; ring
    · simpa [M, activeEnergyCut, hE] using hJD

/-- The zero-spectator ordinary radial lift at total valence six is bounded
by the cube of the common lab-energy sublevel times both Hilbert norms. -/
theorem fastSix_lift_bound {c : Constants} {x : Realized c} (p : Packets x)
    (ϑ : Cutoff) (a b : ℕ) (h : a+b = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : CollisionData) {D : ℝ}, 0 < D → c.vertex * D ≤ 1 →
      ∀ (u v : x.H.E), boundedEnergy x D u → boundedEnergy x D v →
        ‖RadialForms.lifted x
          (RadialForms.active p ϑ (some 1) (ordinaryBlock (r := 2+a) (s := 2+b) A c))
          0 u v‖ ≤ C * D^3 * ‖u‖ * ‖v‖ := by
  obtain ⟨Q, hQ, hEntry⟩ := exists_balanced_entry_price p a b
  obtain ⟨J, hJ, hPrice⟩ := fastSix_balanced_price c a b h
  let Λ := occupationRadialBound ϑ
  have hΛ : 0 ≤ Λ := occupationRadialBound_nonneg ϑ
  let C := Q * J * Λ / 2
  refine ⟨C, div_nonneg (mul_nonneg (mul_nonneg hQ hJ) hΛ) two_pos.le, ?_⟩
  intro A D hD hD₁ u v hu hv
  let U := invariant c (x.F.wave (2+a) u)
  let V := invariant c (x.F.wave (2+b) v)
  let Tu := LogMass.transform ϑ (some 1) U
  let Tv := LogMass.transform ϑ (some 1) V
  let K : BlockLaw := fun _ _ => ordinaryBlock A c
  let M := activeEnergyCut D K (2+a) (2+b)
  have hμ := p.coarea (2+a) (2+b) (by omega) (by omega)
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hCutL : RadialForms.entry p M U Tv = RadialForms.entry p (K (2+a) (2+b)) U Tv := by
    apply fastSix_entry_cut
    filter_upwards [hL.ae (fastSix_invariant_support (2+a) u hu)] with z hz he
    exact Or.inl (hz he)
  have hCutR : RadialForms.entry p M Tu V = RadialForms.entry p (K (2+a) (2+b)) Tu V := by
    apply fastSix_entry_cut
    filter_upwards [hμ.1, hR.ae (fastSix_invariant_support (2+b) v hv)] with z hz hRight he
    exact Or.inr (hRight (by rwa [← hz.2.2]))
  obtain ⟨huLp, hTuLp, huNorm, hTuNorm⟩ := fastSix_wave_norms ϑ a u
  obtain ⟨hvLp, hTvLp, hvNorm, hTvNorm⟩ := fastSix_wave_norms ϑ b v
  obtain ⟨hMeas, hPoint⟩ := hPrice A hD hD₁
  have hJD : 0 ≤ J * D^3 := mul_nonneg hJ (pow_nonneg hD.le _)
  have hQJD := mul_nonneg hQ hJD
  let E := Q * J * Λ * D^3 * ‖u‖ * ‖v‖
  have hLeft : ‖RadialForms.entry p M U Tv‖ ≤ E := by
    refine (hEntry M (J * D^3) hJD hMeas hPoint U Tv huLp hTvLp).2.trans ?_
    calc
      _ ≤ Q * (J * D^3) * ‖u‖ * (Λ * ‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left huNorm hQJD) hTvNorm (Real.sqrt_nonneg _)
          (mul_nonneg hQJD (norm_nonneg _))
      _ = E := by dsimp only [E]; ring
  have hRight : ‖RadialForms.entry p M Tu V‖ ≤ E := by
    refine (hEntry M (J * D^3) hJD hMeas hPoint Tu V hTuLp hvLp).2.trans ?_
    calc
      _ ≤ Q * (J * D^3) * (Λ * ‖u‖) * ‖v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTuNorm hQJD) hvNorm (Real.sqrt_nonneg _)
          (mul_nonneg hQJD (mul_nonneg hΛ (norm_nonneg _)))
      _ = E := by dsimp only [E]; ring
  rw [fastSix_lift_zero]
  change ‖(RadialForms.entry p (K (2+a) (2+b)) U Tv -
    RadialForms.entry p (K (2+a) (2+b)) Tu V) / 4‖ ≤ _
  rw [← hCutL, ← hCutR, norm_div, Complex.norm_ofNat]
  calc
    _ ≤ (E + E) / 4 := div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add hLeft hRight)) (by norm_num)
    _ = C * D^3 * ‖u‖ * ‖v‖ := by dsimp only [C, E]; ring

end QG.Scalar.Scattering
