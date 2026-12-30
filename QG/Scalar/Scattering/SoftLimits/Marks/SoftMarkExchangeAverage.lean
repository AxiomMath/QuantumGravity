import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeStep

/-! Common dilation under the two physical active-sample averages.
The active samples vary with the shrinking opening of the original cap. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift
namespace SoftMarkExchange

variable {A : SoftMarkExchange} {c : Constants} {D : RareGapCut} {B : ℝ}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {r R : ℝ}
    {a t s d T : ℕ → ℝ} {u : ℕ → Sector 2} {j : ℕ → ℕ}

private theorem mean_zero (A : SoftMarkExchange) (D : RareGapCut)
    (G : SoftMarkCutoff c P Q r R) (B : ℝ)
    (j : ℕ) (a t s d : ℝ) (u : Sector 2)
    {x : Shell 1 × Shell 2} (h : x.1 0 = 0) (p : Space3) :
    softMarkMean (A.row c a) (A.sample c D B j a t s d u G.weight) x p = 0 := by
  have h₀ : G.weight x = 0 := by
    by_contra hn
    have hl := (G.band (k := x.1) (q := x.2) hn).1.1
    rw [h,norm_zero] at hl
    exact G.lower.not_ge hl
  simp only [softMarkMean,sample,amplitude,h₀,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]

set_option maxHeartbeats 1350000 in
theorem mean_step (hc : SoftMarkCrossed A.slots A.order)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (hu : ∀ l, u l ∈ F) (G : SoftMarkCutoff c P Q r R)
    (ha : Tendsto a atTop (𝓝[>] 0)) (hT : Tendsto T atTop atTop)
    (hd : ∀ l, |a l * t l| ≤ T l ∧ |a l * d l| ≤ T l)
    {C : ℝ} (hbox : ∀ᶠ n in atTop, SoftMarkRowBox (A.row c (a n))
      (A.sample c D B (j n) (a n) (t n) (s n) (d n) (u n) G.weight) C G.M)
    {δ : ℝ} (hpos : 0 < δ) {x : Shell 1 × Shell 2} {p : Space3}
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hv : ∀ i, fastTreeIncident (A.post x.2 p ∘ A.order) i ≠ 0)
    {α β : ℂ}
    (hX : Tendsto (fun y : ℕ × (Space3 × Space3) =>
      A.split.scaled c D (j y.1) (a y.1) y.2)
      (atTop ×ˢ 𝓝 (A.post x.2 p (A.order 0),A.post x.2 p (A.order 1))) (𝓝 α))
    (hY : Tendsto (fun y : ℕ × (Space3 × Space3) =>
      A.join.scaled c D (j y.1) (a y.1) y.2)
      (atTop ×ˢ 𝓝 (softMarkTurn A.turn x.2 p)) (𝓝 β)) :
    Tendsto (fun n =>
      let f := softMarkMean (A.row c (a n))
        (A.sample c D B (j n) (a n) (t n) (s n) (d n) (u n) G.weight)
      let e := 1 + δ / T n
      f (e • x) (e • p) -
        cis (δ / T n * softMarkAngle true (a n * t n) (a n * s n) x.2 p) * f x p)
      atTop (𝓝 0) := by
  by_cases hx : x.1 0 = 0
  · have he (e : ℝ) : (e • x).1 0 = 0 := by simp [hx]
    simp only [mean_zero _ _ _ _ _ _ _ _ _ _ hx,mean_zero _ _ _ _ _ _ _ _ _ _ (he _),
      mul_zero,sub_zero,tendsto_const_nhds]
  have hw : c.hbar • x.1 0 ≠ 0 := smul_ne_zero c.quantum.ne' hx
  let e n := 1 + δ / T n
  have he : Tendsto e atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := δ)).div_atTop hT)
  let f n := A.sample c D B (j n) (a n) (t n) (s n) (d n) (u n) G.weight
  let k n := A.row c (a n) x p
  let L := (atTop ×ˢ (⊤ : Filter Sample)) ⊓
    𝓟 {y : ℕ × Sample | activeSample (k y.1) y.2}
  have hn : Tendsto Prod.fst L atTop := tendsto_fst.mono_left inf_le_left
  have hz : ∀ᶠ y in L, activeSample (k y.1) y.2 :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h)
  have hstep := sample_step (A := A) (x := x) (j := j) (b := a)
    (z := Prod.snd) (t := t ∘ Prod.fst) (d := d ∘ Prod.fst)
    hc hB hb hard hf (.of_forall fun y => hu y.1) G.continuous hn
    (ha.comp hn) (hT.comp hn) (.of_forall fun y => hd y.1) (s ∘ Prod.fst)
    hpos hp hw hv hz hX hY (C := C)
    ((hn.eventually hbox).mono fun y hy => (hy.2.2 x p y.2).1)
  have havg := softMark_average_step (k := k) he
    (row_eventually (x := x) (A := A) hB hb ha hp hw)
    (f := fun n => f n x p) (g := fun n => f n (e n • x) (e n • p))
    (hbox.mono fun _ h => ⟨h.integrable x p,fun z h₀ => ((h.2.2 x p z).2 h₀).2.2.2⟩)
    (hbox.mono fun n h => by
      rw [show e n • k n = A.row c (a n) (e n • x) (e n • p) from (A.row_smul _ _ _ _ _).symm]
      exact ⟨h.integrable _ _,fun z h₀ => ((h.2.2 _ _ z).2 h₀).2.2.2⟩)
    (fun n => cis (δ / T n * softMarkAngle true (a n * t n) (a n * s n) x.2 p)) hstep
  simp only [softMarkMean,row_smul]
  exact havg

end SoftMarkExchange

end QG.Scalar.Scattering
