import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkApart
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOne
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBands
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLow
import QG.Scalar.Scattering.Shifts.SoftShiftAdjoint
import QG.Scalar.Scattering.SoftLimits.Packets.LocalHard

/-! At weight one either cubic walk may be paired with the opposite
injection after any three skew shifts. Keep the two free dates independent
and allow the cubic output to be cut to an arbitrary occupation. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower
open private fastTreeReadout_recover from QG.Scalar.Scattering.Trees.Expansion.FastTreeReadout
open private softMarkLow_timed_zero from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLow

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {P Q : Set (Shell 2)}
    {a : ℕ → ℝ} {B D δ r R : ℝ} {n : ℕ} {G : RareGapCut}

private theorem softMark_skew (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (s : ℝ) (i : ℕ) (u v : x.H.E) :
    let J := delayFreeConjugate x (hardShiftGatedSkew hB hb) s
    ⟪(J ^ i) v,u⟫_ℂ = 0 ↔ ⟪v,(J ^ i) u⟫_ℂ = 0 := by
  intro J
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' J, mul_apply_eq_comp]
    have he : ⟪(J ^ i) v,J u⟫_ℂ = -⟪J ((J ^ i) v),u⟫_ℂ := by
      dsimp only [J]
      rw [softShift_adjoint_inner,hardShiftGatedSkew_adjoint]
      simp only [delayFreeConjugate_apply,neg_apply,map_neg,inner_neg_left]
    rw [← neg_eq_zero,← he,ih]
    rw [← mul_apply_eq_comp,← pow_succ,← pow_succ']

private theorem softMark_one_count (hF : x.F = S.fock c.hbar)
    (hp : ∀ {m : ℕ} (k : Shell (m+2)),
      softMarkNear P δ (fastTreeIncident k) → ¬softMarkNear Q δ k)
    (hq : ∀ {m : ℕ} (k : Shell (m+2)),
      softMarkNear Q δ (fastTreeIncident k) → ¬softMarkNear P δ k)
    {U : ℕ → Sector n} {X : ℕ → x.H.E} {s : ℕ → ℝ}
    (hX : ∀ m, FastTreeWalk c G (fun l (_ : Unit) => labTimedSector (s l) (cartesian c (U l))) 1
      (fun l _ => S.wave m (x.F.free (s l) (X l))))
    (l : ℕ) (b : ℝ) (hu : ∀ᵐ k ∂volume, cartesian c (U l) k ≠ 0 → softMarkNear P δ (b • k))
    (m : ℕ) :
    CollisionWaveSupported x (fun _ => {k | ¬softMarkNear Q δ (b • k)})
      (orderedCount S m (X l)) := by
  have ht : ∀ᵐ k ∂volume, labTimedSector (s l) (cartesian c (U l)) k ≠ 0 →
      softMarkNear P δ (b • k) :=
    hu.mono fun _ hk hn => hk (fun hz => hn (softMarkLow_timed_zero _ hz))
  intro j
  rw [hF]
  filter_upwards [orderedCount_wave S m j (X l),fastTreeReadout_recover hF (s l) j (X l),
    (hX j).one_away hp hq l () b ht] with k hk he hs hn
  change S.wave j (orderedCount S m (X l)) k ≠ 0 at hn
  refine hs fun hz => hn ?_
  rw [hk,he,softMarkLow_timed_zero _ hz,ite_self]

private theorem softMark_skew_miss (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ P, ∀ {u v : x.H.E},
      CollisionWaveSupported x (softMarkRegion c P a D (δ/4)) u →
      CollisionWaveSupported x (fun _ => {k | ¬softMarkNear P δ ((a⁻¹*c.hbar) • k)}) v →
      ∀ t s : ℝ, let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
        ∀ i j : ℕ, i+j ≤ 3 → ⟪(J s ^ j) v,(J t ^ i) u⟫_ℂ = 0 := by
  filter_upwards [(eventually_all_finset (Finset.range 4)).mpr fun i _ =>
    (eventually_all_finset (Finset.range 4)).mpr fun j _ =>
      softMark_powers x hB hb hD (show 0 < δ/4 by positivity) i j]
    with a ha V u v hu hv t s J i j hij
  apply (softMark_skew x hB hb s j _ _).mpr
  have hle : (i+1 : ℝ)*(δ/4)+j*(δ/4) ≤ δ := by
    have h : (i:ℝ)+j ≤ 3 := by exact_mod_cast hij
    nlinarith
  refine collisionWaveSupported_inner_eq_zero (ha i (Finset.mem_range.mpr (by omega))
    j (Finset.mem_range.mpr (by omega)) V hu t s) hv ?_
  exact fun _ => disjoint_left.mpr fun _ hk hn => hn (hk.2.mono hle)

/-- All projected first-order misses, for the two orientations of the
mixed comparison and all the dates of the two shift powers. -/
theorem softMark_misses (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q) (hr : 0 < r)
    (ha : Tendsto a atTop (𝓝[>] 0)) (U : ℕ → Sector 2) (V : ℕ → Sector 3)
    (hu : ∀ l, supported {k | c.hbar • k ∈ (fun q => a l • q) '' P} (cartesian c (U l)))
    (hv : ∀ l, supported {k | c.hbar • k ∈ softMarkBand Q r R (a l)} (cartesian c (V l)))
    (t s : ℕ → ℝ) (X Y : ℕ → x.H.E)
    (hX : ∀ m, FastTreeWalk c G (fun l (_ : Unit) => labTimedSector (t l) (cartesian c (U l))) 1
      (fun l _ => S.wave m (x.F.free (t l) (X l))))
    (hY : ∀ m, FastTreeWalk c G (fun l (_ : Unit) => labTimedSector (s l) (cartesian c (V l))) 1
      (fun l _ => S.wave m (x.F.free (s l) (Y l)))) :
    ∀ᶠ l in atTop, let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
      ∀ t s : ℝ, ∀ i j : ℕ, i+j ≤ 3 →
        ⟪(J s ^ j) (p.inject 3 (V l)),(J t ^ i) (orderedCount S 3 (X l))⟫_ℂ = 0 ∧
        ∀ m, ⟪(J s ^ j) (orderedCount S m (Y l)),(J t ^ i) (p.inject 2 (U l))⟫_ℂ = 0 := by
  obtain ⟨α,hα,hp⟩ := softMark_apart hard
  obtain ⟨β,hβ,hq⟩ := softMark_apart (hard_swap hard)
  let δ := min α β
  have hδ : 0 < δ := lt_min hα hβ
  have hp' {m} (k : Shell (m+2)) (hk : softMarkNear P δ (fastTreeIncident k)) :
      ¬softMarkNear Q δ k :=
    fun h => hp k (hk.mono (min_le_left _ _)) (h.mono (min_le_left _ _))
  have hq' {m} (k : Shell (m+2)) (hk : softMarkNear Q δ (fastTreeIncident k)) :
      ¬softMarkNear P δ k :=
    fun h => hq k (hk.mono (min_le_right _ _)) (h.mono (min_le_right _ _))
  obtain ⟨D,hD,hband⟩ := softMark_bands c hard hr R
  filter_upwards [ha.eventually (hband _ (show 0 < δ/4 by positivity)),
    ha.eventually (softMark_skew_miss x hB hb hD hδ)] with l hl he J t' s' i j hij
  have hle : δ/4 ≤ δ := by linarith
  have hP := (hu l).2.mono fun k hk hn => (hl.1 k (not_imp_comm.mp hk hn)).2.mono hle
  have hQ := (hv l).2.mono fun k hk hn => (hl.2 k (not_imp_comm.mp hk hn)).2.mono hle
  constructor
  · have h₃ := softMark_one_count hF hp' hq' hX l _ hP 3
    rw [← inner_conj_symm,he Q (softMark_inject p (hv l) hl.2) h₃ s' t' j i (by omega),
      map_zero]
  · intro m
    exact he P (softMark_inject p (hu l) hl.1) (softMark_one_count hF hq' hp' hY l _ hQ m)
      t' s' i j hij

end QG.Scalar.Scattering
