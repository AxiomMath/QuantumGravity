import QG.Scalar.Scattering.DatedPackets.FieldTangentLimit
import QG.Scalar.Scattering.DatedPackets.FieldWindowFlow
import QG.Scalar.Scattering.DatedPackets.FieldWindowPath
import QG.Scalar.Scattering.Products.FieldGroupSupport
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! A single product rule on bounded windows yields the action of
the actual unitary group. The Taylor degree is chosen before the
window size and the unbounded physical date. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {n : ℕ}
local instance fieldActionRat : NormedAlgebra ℚ (Op x.H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

private theorem fieldWindowAction_degree (r n : ℕ) (C : ℝ)
    {q ε : ℝ} (hq : 0 < q) (hq₁ : q < 1) (h : 4^(n*n)*q < 1) (hε : 0 < ε) :
    ∃ L : ℕ, C*q^L < ε ∧ n * ((4 : ℝ)^((r+L+1)*n) * C)^n * q^L < ε := by
  let B := n * ((4 : ℝ)^((r+1)*n) * C)^n
  have h₁ : Tendsto (fun L : ℕ => C*q^L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul C
  have h₂ : Tendsto (fun L : ℕ => B*(4^(n*n)*q)^L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).const_mul B
  obtain ⟨L,hL,hl⟩ := ((h₁.eventually_lt_const hε).and (h₂.eventually_lt_const hε)).exists
  refine ⟨L,hL,?_⟩
  convert hl using 1
  dsimp only [B]
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    show (r+L+1)*n*n = (r+1)*n*n+n*n*L by ring, pow_add]
  ring

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : ℕ → ℝ) (B : ℕ → Op x.H) (hB : ∀ j, IsSelfAdjoint (B j))
    (W : ℝ → Unitary x.H x.H)
    (hW : ∀ (s : ℝ) (u : x.H.E), Tendsto (fun j => exp (((s : ℂ) * Complex.I) • B j) u)
      atTop (𝓝 (W s u)))

include hF hB hW in
private theorem fieldWindowAction_compare
    (hD : Tendsto D atTop atTop)
    (hExact : ∀ j k, j+1 ≤ k → ∀ u : x.H.E, boundedEnergy x (D j) u →
      B k u = B (j+1) u)
    (hRule : ∀ j, ∀ᶠ k in atTop, FieldDerivation (x := x) S n (D j) (B k))
    (r j : ℕ) (w w' : ℝ → Fin n → x.H.E)
    (hw : ∀ a i, HasDerivAt (fun b => w b i) (w' a i) a)
    (hl : ∀ a i, w a i ∈ orderedLow S r)
    (he : ∀ a i, boundedEnergy x (D j) (w a i))
    {C δ η : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hη : 0 < η) (s : ℝ)
    (hb : ∀ a, |a| ≤ |s| → ∀ i, ‖w a i‖ ≤ C ∧
      ∀ k, j+1 ≤ k → ‖w' a i - Complex.I • B k (w a i)‖ ≤ C*δ) :
    ∀ᶠ t in cocompact ℝ,
      ‖fieldGroup (x := x) S (r+1) (w s) t - W s (fieldGroup (x := x) S (r+1) (w 0) t)‖ ≤
        (n * ((4 : ℝ)^((r+1)*n) * C)^n * δ + η) * |s| := by
  obtain ⟨l,hlD⟩ := (hD.eventually (eventually_ge_atTop ((n : ℝ)*D j))).exists
  obtain ⟨k,hk,hkl,hjk⟩ := ((hRule j).and
    ((eventually_ge_atTop (l+1)).and (eventually_ge_atTop (j+1)))).exists
  have hc (i) : Continuous (fun a => w a i) :=
    continuous_iff_continuousAt.mpr fun a => (hw a i).continuousAt
  filter_upwards [fieldDefect_uniform S r hk w hc hl he |s| hη] with t ht
  let p (a : ℝ) := fieldGroup (x := x) S (r+1) (w a) t
  let p' (a : ℝ) := fieldTangent (x := x) S (r+1) (w a) (w' a) t
  have hp (a) : HasDerivAt p (p' a) a := fieldGroup_deriv S (r+1) w _ a t (hw a)
  apply fieldWindowFlow_bound B hB W hW p p' hp
  filter_upwards [eventually_ge_atTop (l+1)] with m hm a ha
  have hclip : boundedEnergy x (D l) (p a) := boundedEnergy_mono hlD
    (fieldGroup_energy_fixed S hF (r+1) (w a) t (he a))
  rw [hExact l m hm _ hclip, ← hExact l k hkl _ hclip]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (fieldTangent (x := x) S (r+1) (w a) (fun i => Complex.I • B k (w a i)) t) _).trans
      (add_le_add (fieldTangent_bound S (r+1) _ _ _ hC hδ (fun i => (hb a ha i).1)
        (fun i => (hb a ha i).2 k hjk) t) (ht a ha))

include hF hB hW in
/-- An unbounded colour prefix acts independently on every finite tuple
if its stabilized generators obey the finite-window product rule. -/
theorem fieldGroupAction_of_windows (n : ℕ) (out : Bool)
    (hD : Tendsto D atTop atTop) (hMon : Monotone D)
    (hConv : ∀ u : x.H.E, Tendsto (fun j => x.F.energy.P (Iic (D j)) u) atTop (𝓝 u))
    (hOut : ∀ j k (u : x.H.E), boundedEnergy x (D j) u → boundedEnergy x (D (j+1)) (B k u))
    (hExact : ∀ j k, j+1 ≤ k → ∀ u : x.H.E, boundedEnergy x (D j) u →
      B k u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ k, ‖B k‖ ≤ K*((k : ℝ)+1))
    (hLow : ∀ k r (u : x.H.E), u ∈ orderedLow S r → B k u ∈ orderedLow S (r+1))
    (hZero : ∀ k (u : x.H.E), orderedCount S 0 (B k u) = 0)
    (hRule : ∀ j, ∀ᶠ k in atTop, FieldDerivation (x := x) S n (D j) (B k))
    (t : ℝ) : FieldGroupAction (x := x) S n out (W t) := by
  let P (j : ℕ) := x.F.energy.P (Iic (D j))
  let q := 1 / (4^(n*n) + 1 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    rw [div_lt_iff₀ (by positivity)]
    simp
  have hqB : 4^(n*n)*q < 1 := by
    dsimp [q]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    simp
  obtain ⟨d, hd, hPath⟩ := fieldWindowPath_exists S P B hOut hExact hK hBound hLow hZero
    (fun j k hjk _ hu => boundedEnergy_mono (hMon hjk) hu) hq hq₁
  refine fieldGroupAction_of_local S n out W (fieldWindowFlow_add B hB W hW) hd ?_ t
  intro s hs
  refine fieldGroupAction_of_energyClips S hF n out (W s) D hConv ?_
  intro j r v hv hv₀ hvE ε hε
  choose c₀ hc₀ hpaths using fun i => hPath j r (v i) (hvE i) (hv i) (hv₀ i)
  let C := 1 + ∑ i, c₀ i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc₀ i)
  have hc (i) : c₀ i ≤ C := (Finset.single_le_sum (f := c₀) (fun k _ => hc₀ k)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let η := ε / (2*(|s|+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : (η+η)*|s| ≤ ε := by
    have he : η * (2*(|s|+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨L,hL,hL'⟩ := fieldWindowAction_degree r n C hq hq₁ hqB hη
  choose a a' ha had hal haz hae hab using fun i => hpaths i L
  let w (b : ℝ) (i : Fin n) := a i b
  let w' (b : ℝ) (i : Fin n) := a' i b
  have hw : w 0 = v := funext ha
  have hδ : 0 ≤ q^L := pow_nonneg hq.le _
  have hb (b : ℝ) (h : |b| ≤ |s|) (i : Fin n) :
      ‖w b i‖ ≤ C ∧ ∀ k, j+L+1 ≤ k → ‖w' b i - Complex.I • B k (w b i)‖ ≤ C*q^L := by
    obtain ⟨h₁,h₂⟩ := hab i b (h.trans hs)
    exact ⟨h₁.trans (hc i), fun k hk =>
      (h₂ k hk).trans (mul_le_mul_of_nonneg_right (hc i) hδ)⟩
  refine ⟨r+L+1, w s, fun i => orderedLow_mono S (Nat.le_succ _) (hal i s),
    fun i => haz i s, ?_, ?_⟩
  · intro i
    have h := fieldWindowFlow_bound B hB W hW (a i) (a' i) (had i) s (C*q^L)
      ((eventually_ge_atTop (j+L+1)).mono fun k hk b h => (hb b h i).2 k hk)
    rw [ha i] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (by linarith : C*q^L ≤ η+η)
      (abs_nonneg s)).trans hηs)
  · have h := fieldWindowAction_compare S hF D B hB W hW hD hExact hRule (r+L) (j+L) w w'
      (fun b i => had i b) (fun b i => hal i b) (fun b i => hae i b) hC hδ hη s hb
    have ho : times out ≤ cocompact ℝ := by
      cases out
      · exact atBot_le_cocompact
      · exact atTop_le_cocompact
    filter_upwards [h.filter_mono ho] with b hbt
    rw [hw, fieldGroup_change_bound S r hF (by omega : r ≤ r+L+1) hv] at hbt
    exact hbt.trans ((mul_le_mul_of_nonneg_right (add_le_add hL'.le le_rfl)
      (abs_nonneg _)).trans hηs)

end QG.Scalar.Scattering
