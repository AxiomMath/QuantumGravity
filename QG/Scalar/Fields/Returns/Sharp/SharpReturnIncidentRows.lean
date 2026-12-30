import QG.Scalar.Fields.Returns.Sharp.SharpRowBin
import QG.Scalar.Fields.Returns.Sharp.SharpPacketBounds
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The incident rows for the physical closing test are the same
normalized sections that occupy the actual compressed spectral bins. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson

/-- The exact normalized incident packets are supported in one sector.
Their frequencies shrink uniformly and their free energy is bounded
below at the required order. -/
theorem sharpReturn_incident_rows {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p) :
    ∃ d > (0:ℝ), ∃ v : ℕ → x.H.E,
      (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
        ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
        M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i) ∧
      (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
        ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
          n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
          d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) ∧
      (∀ δ > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
        x.F.wave n (v i) k σ ≠ 0 → ∀ j, ‖k j‖ < δ) := by
  let a (i : ℕ) := (i:ℝ)^4
  let d := c.mass*(2*p.κ)^(-(8/3) : ℝ)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hκ : 0 < p.κ := p.price.1
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let Good (i : ℕ) (v : x.H.E) : Prop :=
      (‖v‖ = 1 ∧ M.fixed v = v ∧
        M.compressed.P (Icc (a i-(a i)^(-2 : ℝ)) (a i+(a i)^(-2 : ℝ))) v = v) ∧
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        n = i^8+i^8+3 ∧ (∀ j, frequency c (k j) ≤ 2*(a i)^(-1/4 : ℝ)) ∧
        d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1
  have hHave : ∀ᶠ i : ℕ in atTop, ∃ v : x.H.E, Good i v := by
    filter_upwards [sharpNoHard_normalized_table_packet_section M,
      ha.eventually (eventually_ge_atTop (2:ℝ))] with i hI hA
    obtain ⟨v,g,s,hNorm,hBin,hZero,hWave⟩ := hI
    have hWin : Icc (a i-(a i)^(-2 : ℝ)) (a i+(a i)^(-2 : ℝ)) ⊆ Ici (a i/2) := by
      intro t ht
      have hp : (a i)^(-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      exact (show a i/2 ≤ a i-(a i)^(-2 : ℝ) from by linarith).trans ht.1
    have hComp := sharpRow_compressed_bin M (a i) (by positivity : 0 ≤ (a i)^(-2 : ℝ)) hBin
    refine ⟨v,⟨hNorm,hComp⟩,fun n => ?_⟩
    by_cases hn : n = i^8+i^8+3
    · subst n
      filter_upwards [hWave] with k hk σ hσ
      have hw : Body.sectionWave p x (a i) false false
          (Icc (a i-(a i)^(-2 : ℝ)) (a i+(a i)^(-2 : ℝ))) g k σ ≠ 0 := by
        intro hz
        apply hσ
        rw [congrFun hk σ]
        change s * _ = 0
        rw [hz,mul_zero]
      obtain ⟨hfreq,henergy⟩ := noHard_section_outer_support_of_window p
        (show 1 < a i from by linarith) hWin g k σ hw
      refine ⟨rfl,hfreq,?_⟩
      have hfree := freeTotal_div_mass c k
      change (freeTotal c.hbar k).1 / c.mass = Body.energy c k at hfree
      rw [← hfree] at henergy
      exact (show d*(a i)^(5/3 : ℝ) =
        ((2*p.κ)^(-(8/3) : ℝ) * (a i)^(5/3 : ℝ))*c.mass from by dsimp [d]; ring).trans_le
        ((le_div_iff₀ hm).mp henergy)
    · filter_upwards [hZero n hn] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim
  let v (i : ℕ) := if h : ∃ u : x.H.E, Good i u then h.choose else 0
  have hRow : ∀ᶠ i in atTop, Good i (v i) := hHave.mono fun i hi => by
    simpa only [v,dite_eq_left hi] using hi.choose_spec
  refine ⟨d,hd,v,hRow.mono (fun _ h => h.1),hRow.mono (fun _ h => h.2),?_⟩
  intro δ hδ
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hpow := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp ha).const_mul (2:ℝ)
  have hLim : Tendsto (fun i => 2*(a i)^(-1/4 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,neg_div] using hpow
  filter_upwards [hRow,hLim.eventually_lt_const (mul_pos hL hδ)] with i hi hs n
  filter_upwards [hi.2 n] with k hk σ hn j
  exact (mul_lt_mul_iff_right₀ hL).mp (((hk σ hn).2.1 j).trans_lt hs)

end QG.Scalar.Fields
