import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeLimit

/-! Increment of the exact phase at either insertion date. Only the
homogeneous crossed gaps survive the slow dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift Fields
open private softShiftShell_scaled from QG.Scalar.Scattering.SoftLimits.Packets.SoftSample
open private softMarkStrip_cis_mul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStrip

namespace SoftMarkExchange

variable {ι : Type*} {L : Filter ι} {c : Constants} {A : SoftMarkExchange} {B : ℝ}
    {x : Shell 1 × Shell 2} {p : Space3} {a t s d T : ι → ℝ} {z : ι → Sample}

theorem phase_step (hc : SoftMarkCrossed A.slots A.order)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (ha : Tendsto a L (𝓝[>] 0))
    (hT : Tendsto T L atTop) (hd : ∀ᶠ n in L, |a n * t n| ≤ T n ∧ |a n * d n| ≤ T n)
    (s : ι → ℝ) {b : ℝ} (hpos : 0 < b)
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hw : c.hbar • x.1 0 ≠ 0) (hz : ∀ᶠ n in L, activeSample (A.row c (a n) x p) (z n)) :
    Tendsto (fun n =>
      let e := 1 + b / T n
      let P := A.phase c (a n) (t n) (s n) (d n)
      P (e • x) (e • p) (z n) - P x p (z n) -
        b / T n * softMarkAngle true (a n * t n) (a n * s n) x.2 p) L (𝓝 0) := by
  let w := A.post x.2 p
  let q := c.hbar • firstTwo w
  let k n := A.row c (a n) x p
  have hk : Tendsto (fun n => (a n)⁻¹ • k n) L (𝓝 (Fin.snoc q 0)) :=
    softShiftShell_scaled ha tendsto_const_nhds tendsto_const_nhds
  have hgood : ∀ᶠ n in L, markedShell (k n) ∧ activeSample (k n) (z n) ∧
      future (shifted c (k n) A.emitter (z n).1) := by
    filter_upwards [softShiftShell_window c hB hb ha tendsto_const_nhds tendsto_const_nhds hp hw,hz]
      with n h₁ h₂
    exact ⟨h₁.2.1,h₂,h₁.2.2.2 _ _ h₂.1⟩
  have hgap := softMark_sample_gap c (r := fun n => a n * t n) (d := fun n => a n * d n)
    A.emitter (w 2) A.order b hpos hT hd (ha.eventually self_mem_nhdsWithin) hk hp hgood
  have h₀ : (Fin.snoc (c.hbar⁻¹ • q) (w 2) : Shell 3) = w := by
    rw [show c.hbar⁻¹ • q = firstTwo w from inv_smul_smul₀ c.quantum.ne' _]
    funext i
    fin_cases i <;> rfl
  have hphase : softMarkSplitGap (w ∘ A.order) = ‖p‖ + ‖x.2 1‖ - ‖p + x.2 1‖ :=
    (hc x.2 p).2
  refine hgap.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  have he : 0 ≤ 1 + b / T n := by positivity
  simp only [phase,softMarkAngle,↓reduceIte,Prod.smul_snd,Pi.smul_apply,
    row_smul,post_smul,h₀,hphase,← smul_sub,norm_smul,Real.norm_of_nonneg he,w,k]
  ring

private theorem cis_step {f g r : ι → ℝ} {u v : ι → ℂ}
    (hφ : Tendsto (fun n => g n - f n - r n) L (𝓝 0))
    (h : Tendsto (fun n => v n - u n) L (𝓝 0))
    (hu : IsBoundedUnder (· ≤ ·) L (fun n => ‖u n‖)) :
    Tendsto (fun n => cis (g n) * v n - cis (r n) * (cis (f n) * u n)) L (𝓝 0) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have ht : Tendsto (fun n => cis (g n - f n - r n) - 1) L (𝓝 0) := by
    have h₀ : cis 0 = 1 := by simp [cis]
    simpa only [Function.comp_apply,h₀,sub_self] using
      ((hcis.tendsto 0).comp hφ).sub (tendsto_const_nhds (x := (1:ℂ)))
  have hb (q : ι → ℝ) : IsBoundedUnder (· ≤ ·) L (fun n => ‖cis (q n)‖) :=
    ⟨1,show ∀ᶠ n in L, ‖cis (q n)‖ ≤ 1 from
      .of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le⟩
  have he := (isBoundedUnder_le_mul_tendsto_zero (hb g) h).add
    ((ht.zero_mul_isBoundedUnder_le (hb (fun n => r n + f n))).zero_mul_isBoundedUnder_le hu)
  rw [add_zero] at he
  refine he.congr fun n => ?_
  rw [sub_mul,softMarkStrip_cis_mul,show g n - f n - r n + (r n + f n) = g n by ring,
    ← mul_assoc (cis (r n)),softMarkStrip_cis_mul]
  ring

set_option maxHeartbeats 1050000 in
theorem sample_step {D : RareGapCut} {P Q : Set (Shell 2)} {F : Set (Sector 2)}
    {u : ι → Sector 2} {χ : Shell 1 × Shell 2 → ℝ}
    (hc : SoftMarkCrossed A.slots A.order)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (hu : ∀ᶠ l in L, u l ∈ F) (hχ : Continuous χ)
    {j : ℕ → ℕ} {b : ℕ → ℝ} {n : ι → ℕ} (hn : Tendsto n L atTop)
    (ha : Tendsto (b ∘ n) L (𝓝[>] 0)) (hT : Tendsto T L atTop)
    (hd : ∀ᶠ l in L, |b (n l) * t l| ≤ T l ∧ |b (n l) * d l| ≤ T l)
    (s : ι → ℝ) {δ : ℝ} (hpos : 0 < δ)
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hw : c.hbar • x.1 0 ≠ 0)
    (hv : ∀ i, fastTreeIncident (A.post x.2 p ∘ A.order) i ≠ 0)
    (hz : ∀ᶠ l in L, activeSample (A.row c (b (n l)) x p) (z l))
    {α β : ℂ}
    (hX : Tendsto (fun y : ℕ × (Space3 × Space3) =>
      A.split.scaled c D (j y.1) (b y.1) y.2)
      (atTop ×ˢ 𝓝 (A.post x.2 p (A.order 0),A.post x.2 p (A.order 1))) (𝓝 α))
    (hY : Tendsto (fun y : ℕ × (Space3 × Space3) =>
      A.join.scaled c D (j y.1) (b y.1) y.2)
      (atTop ×ˢ 𝓝 (softMarkTurn A.turn x.2 p)) (𝓝 β))
    {C : ℝ} (hC : ∀ᶠ l in L, ‖A.sample c D B (j (n l)) (b (n l)) (t l) (s l) (d l)
      (u l) χ x p (z l)‖ ≤ C) :
    Tendsto (fun l =>
      let e := 1 + δ / T l
      let f := A.sample c D B (j (n l)) (b (n l)) (t l) (s l) (d l) (u l) χ
      f (e • x) (e • p) (z l) -
        cis (δ / T l * softMarkAngle true (b (n l) * t l) (b (n l) * s l) x.2 p) *
          f x p (z l)) L (𝓝 0) := by
  have he : Tendsto (fun l => 1 + δ / T l) L (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := δ)).div_atTop hT)
  have hphase := phase_step (A := A) (x := x) (t := t) (d := d) hc hB hb ha hT hd s hpos hp hw hz
  have hamp := amplitude_slow (A := A) (x := x) (j := j) hB hb hard hf hu hχ hn ha he
    hp hw hv hz hX hY
  refine cis_step hphase hamp ⟨C,?_⟩
  simp only [sample,norm_mul,cis,Complex.norm_exp_I_mul_ofReal,one_mul] at hC
  exact hC

end SoftMarkExchange

end QG.Scalar.Scattering
