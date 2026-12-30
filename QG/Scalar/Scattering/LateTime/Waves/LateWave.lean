import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.Collision.Mixed.MixedSubmass
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Cartesian representatives of the conserving prefixes. A single pair
mass margin separates every possible active sublist from the light cone.
The parameter μ is zero before trimming. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {n L : ℕ} {E μ D : ℝ}

/-- Physical energy and Cartesian unit box. The submass here is in the
wave variables, so the corresponding physical margin is ℏ μ. -/
structure LateWaveJet (c : Constants) {n : ℕ} (U : Sector n) (E μ D : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (fun k => U k i)
  support : ∀ k, U k ≠ 0 → ‖k‖ ≤ 1 ∧ (freeTotal c.hbar k).1 ≤ E ∧
    ∀ i j, i ≠ j → μ ≤ invariantMass (nullVec (k i) + nullVec (k j))
  size : ∀ k i, ‖U k i‖ ≤ D
  jet : ∀ k i, ‖fderiv ℝ (fun q => U q i) k‖ ≤ D

def LateWave (x : Realized c) (L : ℕ) (E μ D : ℝ) (u : x.H.E) : Prop :=
  finiteCount x L u ∧ ∀ n ≤ L, ∃ U, x.F.wave n u =ᵐ[volume] U ∧ LateWaveJet c U E μ D

namespace LateWaveJet
variable {U : Sector n}

theorem mono (h : LateWaveJet c U E μ D) {E' μ' D' : ℝ}
    (hE : E ≤ E') (hμ : μ' ≤ μ) (hD : D ≤ D') :
    LateWaveJet c U E' μ' D' :=
  ⟨h.smooth,fun k hk => ⟨(h.support k hk).1,(h.support k hk).2.1.trans hE,
    fun i j hij => hμ.trans ((h.support k hk).2.2 i j hij)⟩,
    fun k i => (h.size k i).trans hD,fun k i => (h.jet k i).trans hD⟩

theorem zero (c : Constants) (n : ℕ) (E μ : ℝ) (hD : 0 ≤ D) :
    LateWaveJet c (0 : Sector n) E μ D := by
  refine ⟨fun _ => contDiff_const,fun _ h => False.elim (h rfl),?_,?_⟩
  · simpa using fun (_ : Shell n) (_ : Spins n) => hD
  · intro k i
    simpa using hD

/-- On the trimmed packet each leg has a polynomial lower bound even
for arbitrarily large boosts of its pair rest frame. -/
theorem leg (h : LateWaveJet c U E μ D) (hμ : 0 ≤ μ) (hn : 2 ≤ n)
    {k : Shell n} (hk : U k ≠ 0) (i : Fin n) : μ^2/4 ≤ ‖k i‖ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hl := pow_le_pow_left₀ hμ ((h.support k hk).2.2 i j hj.symm) 2
  have hu := (norm_le_pi_norm k j).trans (h.support k hk).1
  have he := hl.trans (null_pair_mass_sq_le_energy _ _)
  linarith only [he, mul_le_of_le_one_right (norm_nonneg (k i)) hu]

theorem active {m l : ℕ} {V : Sector (2+m+l)} (h : LateWaveJet c V E μ D)
    {k : Shell (2+m)} {q : Shell l} (hk : V (Fin.append k q) ≠ 0) :
    μ ≤ invariantMass (total k) := by
  let a : Fin 2 ↪ Fin (2+m) := Fin.castAddEmb m
  have hsub := pairSubmass_le_total c k a
  unfold pairSubmass at hsub
  have hsq := le_of_mul_le_mul_left
    ((div_le_div_iff_of_pos_right c.quantum).mp hsub) c.gravity
  have hle := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  apply le_trans _ hle
  have hp := (h.support _ hk).2.2 ((a 0).castAdd l) ((a 1).castAdd l)
    (fun he => (by decide : (0 : Fin 2) ≠ 1) (a.injective (Fin.castAdd_injective _ _ he)))
  simp only [Fin.append_left] at hp
  exact hp

end LateWaveJet

namespace LateWave
variable {u : x.H.E}

theorem mono (h : LateWave x L E μ D u) {E' μ' D' : ℝ}
    (hE : E ≤ E') (hμ : μ' ≤ μ) (hD : D ≤ D') : LateWave x L E' μ' D' u := by
  refine ⟨h.1,fun n hn => ?_⟩
  obtain ⟨U,hw,hj⟩ := h.2 n hn
  exact ⟨U,hw,hj.mono hE hμ hD⟩

theorem cut (h : LateWave x L E μ D u) {B : ℝ} (hE : E < B)
    (hB : B ≤ c.mass * Real.exp (-((L : ℝ)^2))) (hμ : 0 < μ)
    {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hnL : n ≤ L) :
    ∃ U, x.F.wave n (LowerClock.cut x B N u) =ᵐ[volume] U ∧ LateWaveJet c U E μ D := by
  obtain ⟨U,hw,hj⟩ := h.2 n hnL
  refine ⟨U,?_,hj⟩
  filter_upwards [hw, LowerClock.cut_wave x B N n u] with k hu hk
  rw [hk, hu]
  by_cases hz : U k = 0
  · simp [hz]
  have hpos : 0 < (freeTotal c.hbar k).1 := by
    let i : Fin n := ⟨0,by omega⟩
    rw [Boson.freeTotal_time]
    exact lt_of_lt_of_le (mul_pos c.quantum
      ((by positivity : 0 < μ^2/4).trans_le (hj.leg hμ.le hn hz i)))
      (Finset.single_le_sum (f := fun a => c.hbar * ‖k a‖)
        (fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)) (Finset.mem_univ i))
  have hcap : (freeTotal c.hbar k).1 ≤ c.mass * Real.exp (-((n : ℝ)^2)) :=
    ((hj.support k hz).2.1.trans hE.le).trans (hB.trans
      (mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnL) _))) (planck_pos c).le))
  rw [LowerClock.energySlice_eq B n (by omega)]
  exact ite_eq_left ⟨Finset.mem_Icc.mpr ⟨hn,hnN⟩,⟨hpos,(hj.support k hz).2.1.trans_lt hE⟩,hcap⟩

end LateWave

end QG.Scalar.Scattering
