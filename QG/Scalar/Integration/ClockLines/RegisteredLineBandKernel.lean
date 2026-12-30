import QG.Canonical.BlackHoles.HighClock
import QG.Boson.RealFrame
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Fields.Occupation.Rounding

/-! The sharp compression excludes the original one-particle sector. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredLineBandKernel

open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields (rounded_nonneg sector_only_pairing single_sector)

set_option autoImplicit false

private theorem oneParticle_outside_sharp (c : Constants) (s : Schedule) (base J : ℝ)
    (k : Shell 1) : ¬ Guard.sharp c s base J k := by
  let a := rounded (frequency c (k 0))
  have ha : 0 ≤ a := rounded_nonneg (by unfold frequency Constants.length; positivity)
  intro h
  have hr : 1 + a ^ 2 / (1 + a) ≤ a ^ (3 / 4 : ℝ) := by
    simpa only [Guard.A, Guard.B, sumEnergy, Fin.sum_univ_one, a] using h.2.1
  have hden : 0 < 1 + a := by positivity
  by_cases hlarge : 1 ≤ a
  · have he : 1 + a ^ 2 / (1 + a) = a + 1 / (1 + a) := by
      field_simp [hden.ne']
      ring
    have hm := hr.trans (Real.rpow_le_self_of_one_le hlarge (by norm_num : (3 / 4 : ℝ) ≤ 1))
    rw [he] at hm
    linarith [div_pos one_pos hden]
  · have hlt := Real.rpow_lt_one ha (lt_of_not_ge hlarge) (by norm_num : (0 : ℝ) < 3 / 4)
    linarith [div_nonneg (sq_nonneg a) hden.le]

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

private def fockSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem bandProject_zero_of_oneParticle (d : Canonical.BH.Compression x J s) (j : ℕ)
    {v : x.H.E} (hv : ∀ n, n ≠ 1 → x.F.wave n v =ᵐ[volume] 0) :
    Canonical.BH.bandProject d j v = 0 := by
  have hzero : x.F.wave 1 (d.P v) =ᵐ[volume] 0 := by
    filter_upwards [d.projected.2.2.2.2 v 1, d.guard.region.2.2 v 1] with k hp hg
    rw [hp, hg, ite_eq_right (oneParticle_outside_sharp c s d.guard.base J k), ite_self, Pi.zero_apply]
  have hi := sector_only_pairing (fockSectors x) hv (d.P v)
  change ⟪d.P v, v⟫_ℂ = sectorInner (x.F.wave 1 (d.P v)) (x.F.wave 1 v) at hi
  rw [sectorInner_congr hzero EventuallyEq.rfl] at hi
  have hi₀ : ⟪d.P v, v⟫_ℂ = 0 := by simpa [sectorInner] using hi
  have hP : d.P (d.P v) = d.P v := DFunLike.congr_fun d.projected.2.1 v
  have hPv : d.P v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← d.P.adjoint_inner_left, d.projected.1.adjoint_eq, hP]
    exact hi₀
  change d.C.P _ (d.P v) = 0
  rw [hPv, map_zero]

/-- For every original band, the orthonormal one-particle frame lies in
the kernel. This applies to the elementary carrier before any clock
placement and uses no lower bound on the dyad index. -/
theorem bandProject_kernel_infinite (d : Canonical.BH.Compression x J s) (j : ℕ) :
    ¬FiniteDimensional ℂ (Canonical.BH.bandProject d j).ker := by
  classical
  obtain ⟨e, he⟩ := real_frame_exists
  have hmode (i : ℕ) : ∃ v : x.H.E,
      x.F.wave 1 v =ᵐ[volume] exponentialSector (e i) 1 ∧
      ∀ n, n ≠ 1 → x.F.wave n v =ᵐ[volume] 0 :=
    single_sector (fockSectors x) (exponential_valid (he.1 i).1 1)
  choose v hv hsingle using hmode
  intro hfin
  let w : ℕ → (Canonical.BH.bandProject d j).ker :=
    fun i => ⟨v i, bandProject_zero_of_oneParticle d j (hsingle i)⟩
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i l
    change ⟪v i, v l⟫_ℂ = if i = l then 1 else 0
    have hi := sector_only_pairing (fockSectors x) (hsingle l) (v i)
    change ⟪v i, v l⟫_ℂ = sectorInner (x.F.wave 1 (v i)) (x.F.wave 1 (v l)) at hi
    rw [hi, sectorInner_congr (hv i) (hv l), exponential_inner]
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using he.2.1 i l
  exact Module.Finite.not_linearIndependent_of_infinite w hw.linearIndependent

end QG.Scalar.Integration.RegisteredLineBandKernel
