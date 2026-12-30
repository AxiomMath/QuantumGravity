import QG.Canonical.BlackHoles.Capture
import QG.Boson.AmpSpace
import QG.Boson.Coherent
import QG.Scalar.Fields.Occupation.FockSector

/-! The actual undilated one-particle rail vectors, with the normalization
specified by the physical occupied columns. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Binding.AxialOneParticle

variable {H : Hilbert} {ħ : ℝ}

private def sectors (F : Fock H ħ) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- Select one particle from the exponential of a valid amplitude using
the original Fock number resolution. -/
def one (F : Fock H ħ) (u : Amp) : H.E :=
  F.number.P {1} (F.expVec u)

theorem wave_eq (F : Fock H ħ) {u : Amp} (hu : Amplitude u) :
    F.wave 1 (one F u) =ᵐ[volume] exponentialSector u 1 := by
  filter_upwards [F.count {1} (measurableSet_singleton _) 1 (F.expVec u),
    F.exponential u hu 1] with k h₁ h₂
  simpa only [one, Nat.cast_one, Set.mem_singleton_iff, ite_true, h₂] using h₁

theorem wave_off (F : Fock H ħ) (u : Amp) {n : ℕ} (hn : n ≠ 1) :
    F.wave n (one F u) =ᵐ[volume] 0 := by
  have h : (n : ℝ) ≠ 1 := by exact_mod_cast hn
  filter_upwards [F.count {1} (measurableSet_singleton _) n (F.expVec u)] with k hk
  simpa only [one, Set.mem_singleton_iff, ite_eq_right h, Pi.zero_apply] using hk

/-- The physical one-sector coordinate carries the amplitude pairing
with no factorial or scale correction. -/
theorem one_inner (F : Fock H ħ) {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    ⟪one F u, one F v⟫_ℂ = pairAmp u v := by
  have h := Fields.sector_only_pairing (sectors F) (fun m hm => wave_off F v hm) (one F u)
  change _ = sectorInner (F.wave 1 (one F u)) (F.wave 1 (one F v)) at h
  rw [h, sectorInner_congr (wave_eq F hu) (wave_eq F hv), exponential_inner]
  simp

theorem vacuum_inner_one (F : Fock H ħ) (u : Amp) :
    ⟪F.o, one F u⟫_ℂ = 0 := by
  have h := Fields.sector_only_pairing (sectors F) (fun m hm => wave_off F u hm) F.o
  change _ = sectorInner (F.wave 1 F.o) (F.wave 1 (one F u)) at h
  rw [h, sectorInner_congr (vacuum_positive F (by decide : 1 ≠ 0)) EventuallyEq.rfl]
  simp [sectorInner]

private theorem inner_one_left (F : Fock H ħ) {u : Amp} (hu : Amplitude u) (w : H.E) :
    ⟪one F u, w⟫_ℂ = sectorInner (exponentialSector u 1) (F.wave 1 w) := by
  rw [← (F.inner (one F u) w).tsum_eq]
  rw [tsum_eq_single 1, sectorInner_congr (wave_eq F hu) EventuallyEq.rfl]
  intro n hn
  rw [sectorInner_congr (wave_off F u hn) EventuallyEq.rfl]
  simp [sectorInner]

/-- An action on the full coherent line determines its action on the
actual one-particle vector by equality of its degree-one coefficients. -/
theorem one_intertwines (F : Fock H ħ) (U : Unitary H H) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v)
    (h : ∀ z : ℂ, U (F.expVec (z • u)) = F.expVec (z • v)) :
    U (one F u) = one F v := by
  apply ext_inner_right ℂ
  intro w
  let a n := sectorInner (exponentialSector u n) (F.wave n (U.symm w))
  let b n := sectorInner (exponentialSector v n) (F.wave n w)
  have hsum (f : Amp) (hf : Amplitude f) (z : ℂ) (y : H.E) :
      HasSum (fun n => sectorInner (exponentialSector f n) (F.wave n y) * z ^ n)
        ⟪F.expVec (conj z • f), y⟫_ℂ := by
    apply (F.inner (F.expVec (conj z • f)) y).congr_fun
    intro n
    rw [sectorInner_congr (F.exponential _ (amplitude_smul _ hf) n) EventuallyEq.rfl,
      exponential_scale, sector_smul_left, map_pow, starRingEnd_self_apply, mul_comm]
  have hEq (z : ℂ) : ⟪F.expVec (conj z • u), U.symm w⟫_ℂ = ⟪F.expVec (conj z • v), w⟫_ℂ := by
    rw [← U.inner_map_map, U.apply_symm_apply, h]
  have hz (z : ℂ) : HasSum (fun n => (a n - b n) * z ^ n) 0 := by
    simpa only [sub_mul, hEq z, sub_self] using (hsum u hu z (U.symm w)).sub (hsum v hv z w)
  have hab := sub_eq_zero.mp (power_coeff_zero hz 1)
  rw [← U.symm.inner_map_map (U (one F u)), U.symm_apply_apply, inner_one_left F hu,
    inner_one_left F hv]
  exact hab

theorem one_smul (F : Fock H ħ) {u : Amp} (hu : Amplitude u) (z : ℂ) :
    one F (z • u) = z • one F u := by
  apply (sectors F).ext
  intro n
  change F.wave n (one F (z • u)) =ᵐ[volume] F.wave n (z • one F u)
  by_cases hn : n = 1
  · subst n
    refine (wave_eq F (amplitude_smul z hu)).trans ?_
    rw [exponential_scale, pow_one]
    exact ((wave_eq F hu).const_smul z).symm.trans
      ((sectors F).wave_smul 1 z (one F u)).symm
  · filter_upwards [wave_off F (z • u) hn, wave_off F u hn,
      (sectors F).wave_smul n z (one F u)] with k h₁ h₂ h₃
    change F.wave n (z • one F u) k = (z • F.wave n (one F u)) k at h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp

/-- This vector uses the exact factor √2 of the frozen undilated axial
launch. The choice is independent of the later physical radius. -/
def rail (F : Fock H ħ) (a : Frame5) (j : Fin 5) : H.E :=
  one F ((Real.sqrt 2 : ℂ) • a j false)

theorem rail_wave (F : Fock H ħ) {a : Frame5} (ha : canonical a) (j : Fin 5) :
    (∀ n, n ≠ 1 → F.wave n (rail F a j) =ᵐ[volume] 0) ∧
    ∀ᵐ k ∂volume, ∀ i, F.wave 1 (rail F a j) k i =
      Real.sqrt 2 * a j false (k 0) (i 0) := by
  refine ⟨fun n hn => wave_off F _ hn, ?_⟩
  filter_upwards [wave_eq F (amplitude_smul (Real.sqrt 2 : ℂ) (ha.1 j).1)] with k hk i
  rw [rail, hk]
  simp [exponentialSector, Pi.smul_apply, smul_eq_mul]

/-- Canonical quadratures with the standard complex structure give an
orthonormal array of the five literal rails. -/
theorem rail_orthonormal (F : Fock H ħ) {a : Frame5} (ha : canonical a)
    (hp : ∀ j, a j true = Complex.I • a j false) :
    Orthonormal ℂ (rail F a) := by
  rw [orthonormal_iff_ite]
  intro i j
  have him : (pairAmp (a i false) (a j false)).im = 0 := (ha.2 i j).1
  have hr : 2 * (pairAmp (a i false) (a j true)).im = (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simpa [hij] using (ha.2 i j).2.2
  rw [hp j, pair_smul_right, Complex.mul_im] at hr
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hr
  rw [rail, rail, one_inner F (amplitude_smul _ (ha.1 i).1) (amplitude_smul _ (ha.1 j).1),
    pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
    ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply Complex.ext
  · by_cases h : i = j <;> simpa [Complex.mul_re, h] using hr
  · have hzero : ((if i = j then 1 else 0) : ℂ).im = 0 := by split <;> simp
    rw [hzero]
    simp [Complex.mul_im, him]

theorem vacuum_inner_rail (F : Fock H ħ) (a : Frame5) (j : Fin 5) :
    ⟪F.o, rail F a j⟫_ℂ = 0 :=
  vacuum_inner_one F _

open QG.Canonical.BH.AxialInput

private theorem amplitude_of_ae {u v : Amp} (hu : Amplitude u)
    (h : u =ᵐ[volume] v) : Amplitude v := by
  refine ⟨fun i => (memLp_congr_ae (h.fun_comp fun a => a i)).mp (hu.1 i), ?_⟩
  filter_upwards [hu.2, h] with k hk he
  rw [← he]
  exact hk

private theorem axial_of_span_ae {B : Harmonics} {u v : Amp} (hv : Amplitude v)
    (hu : u ∈ Submodule.span ℂ (annularAxial B)) (h : u =ᵐ[volume] v) : axial B v := by
  have ha := amplitude_of_ae hv h.symm
  have hNorm : normAmp (u - v) = 0 := by
    rw [← ampLp_norm (amplitude_sub ha hv), ampLp_sub ha hv, ampLp_congr ha hv h, sub_self, norm_zero]
  exact ⟨fun _ => u, fun _ => hu, hv, Eventually.of_forall fun _ => ha,
    by simpa only [hNorm] using tendsto_const_nhds⟩

private theorem axial_zero (B : Harmonics) : axial B 0 :=
  axial_of_span_ae zero_amplitude (Submodule.zero_mem _) EventuallyEq.rfl

private theorem complement_zero (B : Harmonics) : complement B 0 :=
  ⟨zero_amplitude, fun _ _ => by simp [pairAmp]⟩

/-- The prescribed standard rail has its entire coherent line in the
axial subspace used by the launch parity, with the original Lebesgue norm. -/
theorem standard_axial_smul {B : Harmonics} {a : Frame5} (ha : canonical a)
    (hS : Standard B a) (j : Fin 5) (z : ℂ) :
    axial B (z • a j false) := by
  obtain ⟨f, hf, hs, h⟩ := hS
  have hu : harmonic B 2 j le_rfl f ∈ Submodule.span ℂ (annularAxial B) :=
    Submodule.subset_span ⟨2, j, le_rfl, f, hf, ⟨1, 2, by norm_num, hs⟩, rfl⟩
  exact axial_of_span_ae (amplitude_smul z (ha.1 j).1)
    ((Submodule.span ℂ (annularAxial B)).smul_mem z hu) ((h j).symm.const_smul z)

/-- The ordinary vacuum is even under the specified axial parity. -/
theorem parity_vacuum {c : Constants} {x : Realized c} {B : Harmonics}
    (P : Parity x B) : P.flip x.F.o = x.F.o := by
  simpa [Fock.o] using P.coherent 0 0 (axial_zero B) (complement_zero B)

/-- Each actual undilated rail is odd under the specified axial parity. -/
theorem parity_rail {c : Constants} {x : Realized c} {B : Harmonics}
    (P : Parity x B) {a : Frame5} (ha : canonical a)
    (hS : Standard B a) (j : Fin 5) : P.flip (rail x.F a j) = -rail x.F a j := by
  let u : Amp := (Real.sqrt 2 : ℂ) • a j false
  have hu : Amplitude u := amplitude_smul _ (ha.1 j).1
  have he (z : ℂ) : P.flip (x.F.expVec (z • u)) = x.F.expVec (z • (-u)) := by
    have hz : axial B (z • u) := by
      simpa only [u, smul_smul] using standard_axial_smul ha hS j (z * (Real.sqrt 2 : ℂ))
    simpa only [add_zero, smul_neg] using P.coherent (z • u) 0 hz (complement_zero B)
  change P.flip (one x.F u) = -one x.F u
  rw [one_intertwines x.F P.flip hu (amplitude_neg hu) he, ← neg_one_smul ℂ u,
    one_smul x.F hu, neg_one_smul]

/-- The swapped rails are orthogonal to the ordinary vacuum if the installed
finite exchange commutes with axial parity. -/
theorem vacuum_inner_swapped_rail {c : Constants} {x : Realized c} {B : Harmonics}
    (P : Parity x B) {a : Frame5} (ha : canonical a) (hS : Standard B a)
    (change : Unitary x.H x.H)
    (hChange : ∀ v, P.flip (change v) = change (P.flip v)) (j : Fin 5) :
    ⟪x.F.o, change (rail x.F a j)⟫_ℂ = 0 := by
  have h := P.flip.inner_map_map x.F.o (change (rail x.F a j))
  rw [parity_vacuum P, hChange, parity_rail P ha hS, map_neg, inner_neg_right] at h
  exact (neg_eq_self.mp h)

end QG.Scalar.Binding.AxialOneParticle
