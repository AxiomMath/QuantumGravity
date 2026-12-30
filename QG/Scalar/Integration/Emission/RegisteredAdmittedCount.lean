import QG.Scalar.Integration.Emission.RegisteredAdmittedBand

/-! The actual admitted sectors have polynomial particle count.
Travel and the low residual cost at most r^4. The stage-dependent
width times the squared body mass fits in the same power. The
inserted carrier costs at most seventeen legs, including the character. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView Canonical.EmissionSpace
open QG.Scalar.Microscopic.PhysicalPolygonRead (orderedWave ordered_sampling chart_push_ae IsOccupied)
open QG.Scalar.Microscopic.PhysicalPolygonReconstruction (determines)
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {n : ℕ}
    {initial : ℕ} {e M C τ : ℝ} {k : Shell n} {σ : Spins n}
    {b : Radius} {p : Body.Calibration b}

private theorem union_count (F H P : Finset (Fin n)) :
    n ≤ F.card + H.card + P.card + (F ∪ H ∪ P)ᶜ.card := by
  have h := Finset.card_union_le (F ∪ H) P
  have hu := Finset.card_union_le F H
  have htotal := Finset.card_le_univ (F ∪ H ∪ P)
  rw [Fintype.card_fin] at htotal
  rw [Finset.card_compl, Fintype.card_fin]
  omega

theorem high_count (h : EmissionRest.High c p s e M τ C k σ) :
    (n : ℝ) ≤ C * M ^ 2 + 15 + r s.1 ^ 4 := by
  let a := BodyPlacement.nearestScale M
  let bands : Fin 4 → Set ℝ := ![Body.filling a, BodyPlacement.markerBand a,
    Body.hardBand M, BodyPlacement.partnerBand s C]
  let legs := fun j => BodyPlacement.bandLegs c k (bands j)
  let travel := (legs 0 ∪ legs 1 ∪ legs 2 ∪ legs 3)ᶜ
  obtain ⟨_, _, h₂, h₃, _, h₀, _, _, _, _, ht, _⟩ := h
  change (legs 2).card = 8 at h₂
  change (legs 3).card = 6 ∨ (legs 3).card = 7 at h₃
  change ((legs 0 ∪ legs 1).card : ℝ) ≤ C * M ^ 2 at h₀
  have hcount : (n : ℝ) ≤ ((legs 0 ∪ legs 1).card : ℝ) + (legs 2).card + (legs 3).card +
      (travel.card : ℝ) := by
    exact_mod_cast union_count (legs 0 ∪ legs 1) (legs 2) (legs 3)
  have hh : ((legs 2).card : ℝ) + (legs 3).card ≤ 15 := by
    rcases h₃ with h₃ | h₃ <;> norm_num [h₂, h₃]
  change (travel.card : ℝ) ≤ r s.1 ^ 4 at ht
  linarith only [hcount, h₀, hh, ht]

def countCost (C : ℝ) := 33 + 25 * max |C| 1

theorem inserted_count {C' : ℝ} (odd : Bool)
    (hmass : s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1))
    (hentry : mass s initial ≤ 2 * s.2.1) (hC : C' ≤ max C (r s.1 ^ (1/10:ℝ)))
    (h : EmissionRest.Allowed c p s initial e τ C' k σ) :
    ((16 + scalarCount odd + n : ℕ) : ℝ) ≤ countCost C * r s.1 ^ 4 := by
  have hr := r_one_le s.1
  have hr₄ : 1 ≤ r s.1 ^ 4 := one_le_pow₀ hr
  have hchar : (scalarCount odd : ℝ) ≤ 1 := by cases odd <;> norm_num [scalarCount]
  let K := max |C| (1 : ℝ)
  have hK : 1 ≤ K := le_max_right _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc : 0 ≤ K * r s.1 ^ 4 := by positivity
  push_cast
  change _ ≤ (33 + 25 * K) * r s.1 ^ 4
  rcases h with hlow | ⟨l, hl, _, hhigh⟩
  · linarith only [hlow.1, hr₄, hc, hchar]
  have hpos : 0 < s.2.1 := by linarith only [hr, hmass.1]
  have hspace : 0 ≤ spacing s := by unfold spacing length₂; positivity
  have hle : mass s l ≤ mass s initial :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hspace
  have hM : mass s l ≤ 5 * r s.1 := by linarith only [hle, hentry, hmass.2, hr]
  have hM₀ : 0 ≤ mass s l := mul_nonneg (Nat.cast_nonneg _) hspace
  have hr₂ : 1 ≤ r s.1 ^ 2 := one_le_pow₀ hr
  have hWidth : r s.1 ^ (1/10:ℝ) ≤ r s.1 ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hC' : C' ≤ K * r s.1 ^ 2 := by
    refine hC.trans (max_le ?_ ?_)
    · exact (le_abs_self C).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right hK₀ hr₂))
    · exact hWidth.trans (le_mul_of_one_le_left (sq_nonneg _) hK)
  have hpow : mass s l ^ 2 ≤ 25 * r s.1 ^ 2 := calc
    _ ≤ (5 * r s.1) ^ 2 := pow_le_pow_left₀ hM₀ hM _
    _ = _ := by ring
  have hp : C' * mass s l ^ 2 ≤ K * (25 * r s.1 ^ 4) := calc
    _ ≤ (K * r s.1 ^ 2) * (25 * r s.1 ^ 2) :=
      mul_le_mul hC' hpow (sq_nonneg _) (by positivity)
    _ = _ := by ring
  linarith only [high_count hhigh, hp, hr₄, hchar]

variable {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

theorem placed_count {C' : ℝ} {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ}
    {v : x.H.E} (hmass : s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1))
    (hentry : mass s initial ≤ 2 * s.2.1) (hC : C' ≤ max C (r s.1 ^ (1/10:ℝ)))
    (hF : Residual x p s μ initial e τ C' F) (hv : Placed x A f F v) :
    x.F.number.P (Iic (countCost C * r s.1 ^ 4)) v = v := by
  let U := Iic (countCost C * r s.1 ^ 4)
  have hw (l : ℕ) := x.F.count U measurableSet_Iic l v
  have ho : IsOccupied A (x.F.number.P U v) := by
    intro l
    filter_upwards [hv.1 l, hw l] with k hk hs σ hn
    exact hk σ (fun he => hn (by rw [hs]; split_ifs <;> simp [he]))
  apply determines A _ _ ho hv.1
  intro odd
  let T := A.momenta '' A.domain odd
  have hs (l : ℕ) := Measure.ae_ae_of_ae_prod ((ordered_sampling c odd l T).ae
    (hw (16 + scalarCount odd + l)))
  filter_upwards [chart_push_ae A (QG.Scalar.Binding.HardLarge.placed_wave_support hF hv odd),
    ae_restrict_mem (A.measurable odd).1, ae_all_iff.mpr hs] with q hq hm hS
  have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hm
  rw [hr] at hq
  intro l
  filter_upwards [hq l, hS l] with k hk he σ t
  unfold orderedWave
  rw [he]
  split_ifs with hmem
  · rfl
  · exact (not_ne_iff.mp fun hne =>
      hmem (inserted_count odd hmass hentry hC (hk σ t hne).2)).symm

theorem PhysicalTuples.count {N : ℕ} {G : ℕ → ℕ → Set x.H.E}
    (h : PhysicalTuples x C N G) {d j : ℕ} {u : x.H.E} (hu : u ∈ G d j) :
    x.F.number.P (Iic (countCost C * r j ^ 4)) u = u := by
  obtain ⟨_, s, μ, shape, A, l, e, τ, C', F, f, rfl, hs, hl, hc, _, hF, hv⟩ := h d j _ hu
  exact placed_count hs hl hc hF hv

end QG.Scalar.Integration.RegisteredEmission
