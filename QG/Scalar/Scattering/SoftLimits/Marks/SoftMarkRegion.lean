import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkNear
import QG.Scalar.Scattering.Shifts.SoftShiftSeparated
import QG.Scalar.Scattering.SoftLimits.Packets.Hard

/-! A finite string of dated shifts keeps the spatial total and
perturbs the set of scaled legs by a vanishing amount. The neighbourhood
may be chosen before either date. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open private lowerClock_freeTotal_append from QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase

variable {c : Constants} {x : Realized c} {P : Set (Shell 2)} {a D δ ε B : ℝ}

def softMarkRegion (c : Constants) (P : Set (Shell 2)) (a D δ : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | (freeTotal c.hbar k).1 ≤ D*a ∧ softMarkNear P δ ((a⁻¹*c.hbar) • k)}

private theorem region_iff {n : ℕ} {k : Shell n} :
    k ∈ softMarkRegion c P a D δ n ↔ ∃ p ∈ P,
      dist (total (a⁻¹ • (c.hbar • k))).2 (total p).2 < δ ∧
        k ∈ softShiftRegion c {p} a D δ n := by
  simp only [softMarkRegion,softShiftRegion,softMarkNear,mem_ofPred_eq,smul_smul,
    image_singleton,mem_thickening_iff,mem_singleton_iff,exists_eq_left]
  aesop

theorem softMarkRegion_perm (c : Constants) (P : Set (Shell 2)) (a D δ : ℝ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ softMarkRegion c P a D δ n ↔ k ∈ softMarkRegion c P a D δ n := by
  simp only [softMarkRegion,mem_ofPred_eq,freeTotal_eq_total,
    show c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ from rfl,total_perm,
    show (a⁻¹*c.hbar) • (k ∘ σ) = ((a⁻¹*c.hbar) • k) ∘ σ from rfl,softMarkNear_perm]

private theorem measurableSet_region (n : ℕ) : MeasurableSet (softMarkRegion c P a D δ n) := by
  have hc : Continuous (fun k : Shell n => (freeTotal c.hbar k).1) := by
    unfold freeTotal
    fun_prop
  exact (measurableSet_le hc.measurable measurable_const).inter
    ((isOpen_softMarkNear (m := n) (P := P) (δ := δ)).preimage
      (continuous_const_smul (a⁻¹*c.hbar))).measurableSet

theorem softMarkRegion_subset (n : ℕ) : softMarkRegion c P a D δ n ⊆ softShiftRegion c P a D δ n := by
  rintro k ⟨he,p,hp,_,hl⟩
  rw [← smul_smul] at hl
  exact ⟨he,mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hp,hl⟩⟩

theorem softMark_step (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ P δ, ∀ {u : x.H.E},
      CollisionWaveSupported x (softMarkRegion c P a D δ) u →
      ∀ t, CollisionWaveSupported x (softMarkRegion c P a (2*D) (δ+ε))
        (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u) := by
  have he : 0 < 2*D := by positivity
  filter_upwards [self_mem_nhdsWithin,softShift_travel c hB hb he hε,
    softShift_radius c hB he hε] with a ha ht hr U η u hu t
  have ha' : 0 < a := ha
  refine softShift_reach hB hb (softMarkRegion_perm _ _ _ _ _)
    (softMarkRegion_perm _ _ _ _ _) measurableSet_region ?_ hu t
  intro n s k hk hm i z hz l r
  have hsame : (total (a⁻¹ • (c.hbar • l))).2 = (total (a⁻¹ • (c.hbar • r))).2 := by
    rw [total_smul _ (inv_pos.mpr ha').le,total_smul _ (inv_pos.mpr ha').le,
      ← freeTotal_eq_total,← freeTotal_eq_total]
    simp only [l,r,lowerClock_freeTotal_append,Prod.smul_snd,Prod.snd_add,
      (hardShiftMask_incomingBand c hB hb hk hm i hz.1 z.2).2.1]
  have hmove (p : Shell 2) := softShift_move hB hb ha' {p} η hr ht n s k hk hm i z hz
  simp only [region_iff]
  constructor
  · rintro ⟨p,hp,hd,h⟩
    rw [hsame] at hd
    exact ⟨p,hp,hd.trans_le (le_add_of_nonneg_right hε.le),(hmove p).1 h⟩
  · rintro ⟨p,hp,hd,h⟩
    rw [← hsame] at hd
    exact ⟨p,hp,hd.trans_le (le_add_of_nonneg_right hε.le),(hmove p).2 h⟩

/-- The first and second powers may use different dates. -/
theorem softMark_powers (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hδ : 0 < δ) (m n : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ P, ∀ {u : x.H.E},
      CollisionWaveSupported x (softMarkRegion c P a D δ) u →
      ∀ t s : ℝ, let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
        CollisionWaveSupported x (softMarkRegion c P a (2^n*(2^m*D))
          (((m:ℝ)+1)*δ + n*δ)) ((J s ^ n) ((J t ^ m) u)) := by
  have hrun (i : ℕ) {E : ℝ} (hE : 0 < E) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ P η, ∀ {u : x.H.E},
        CollisionWaveSupported x (softMarkRegion c P a E η) u →
        ∀ t, CollisionWaveSupported x (softMarkRegion c P a (2^i*E) (η+i*δ))
          ((delayFreeConjugate x (hardShiftGatedSkew hB hb) t ^ i) u) := by
    induction i with
    | zero => exact .of_forall fun _ _ _ _ h _ => by simpa using h
    | succ i ih =>
      filter_upwards [ih,softMark_step x hB hb (show 0 < 2^i*E by positivity) hδ]
        with a ha hstep U η u hu t
      rw [pow_succ' (delayFreeConjugate _ _ _),mul_apply_eq_comp,
        pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hstep U _ (ha U η hu t) t
  filter_upwards [hrun m hD,hrun n (show 0 < 2^m*D by positivity)] with a hm hn U u hu t s J
  rw [add_mul,one_mul,add_comm ((m:ℝ)*δ)]
  exact hn U _ (hm U _ hu t) s

end QG.Scalar.Scattering
