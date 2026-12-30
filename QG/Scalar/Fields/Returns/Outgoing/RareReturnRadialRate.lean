import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialPairs

/-! A subpower energy ceiling and column norm preserve the radial `1/L` rate. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Scattering QG.Canonical
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

private theorem radialSubpower_mono {f g : ℝ → ℝ} (hg : subpower atTop id g 0)
    (h : ∀ᶠ L in atTop, |f L| ≤ |g L|) : subpower atTop id f 0 := by
  intro ε hε
  filter_upwards [h, hg ε hε] with L hfg hgp using hfg.trans hgp

private theorem radialSubpower_const (C : ℝ) : subpower atTop id (fun _ : ℝ => C) 0 := by
  intro ε hε
  simpa only [id_eq, zero_add] using (tendsto_rpow_atTop hε).eventually_ge_atTop |C|

private theorem radialSubpower_mul {f g : ℝ → ℝ} (hf : subpower atTop id f 0)
    (hg : subpower atTop id g 0) : subpower atTop id (fun L => f L * g L) 0 := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity), hg (ε/2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with L h₁ h₂ hL
  have hL₀ : 0 < L := by linarith
  simp only [id_eq, zero_add, abs_mul] at h₁ h₂ ⊢
  have h := mul_le_mul h₁ h₂ (abs_nonneg _) (Real.rpow_nonneg hL₀.le _)
  rwa [← Real.rpow_add hL₀, add_halves] at h

private theorem radialSubpower_rpow {f : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : subpower atTop id f 0) (hn : ∀ᶠ L in atTop, 0 ≤ f L) :
    subpower atTop id (fun L => (f L)^p) 0 := by
  intro ε hε
  have hε' : 0 < ε/(1+p) := by positivity
  filter_upwards [hf (ε/(1+p)) hε', hn, eventually_ge_atTop (1 : ℝ)] with L h h₀ hL
  simp only [id_eq, zero_add, abs_of_nonneg h₀, abs_of_nonneg (Real.rpow_nonneg h₀ p)] at h ⊢
  refine (Real.rpow_le_rpow h₀ h hp).trans ?_
  rw [← Real.rpow_mul (zero_le_one.trans hL)]
  apply Real.rpow_le_rpow_of_exponent_le hL
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+p)]
  linarith

private theorem radialSubpower_one_add_of_one_le {f : ℝ → ℝ} (hf : subpower atTop id f 0)
    (h₁ : ∀ᶠ L in atTop, 1 ≤ f L) : subpower atTop id (fun L => 1 + f L) 0 := by
  apply radialSubpower_mono (radialSubpower_mul (radialSubpower_const 2) hf)
  filter_upwards [h₁] with L h
  have h₀ : 0 ≤ f L := zero_le_one.trans h
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

variable {c : Constants} {x : Realized c}

/-- The fixed-count lab comparison, applied to any family of bounded-count
columns with subpower comoving ceilings and Hilbert norms, yields one
subpower price for both signs of the installed radial correction. -/
theorem rareReturn_radial_fixedCount_rate {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N b : ℕ} {a h₀ C : ℝ} (ha : 0 ≤ a) (h₀pos : 0 < h₀) (hC : 0 ≤ C)
    (h₀B : h₀ < c.mass * R.M.B) (hRate : RareReturnLowerFixedCount R N a h₀ C b)
    (D : ℝ → ℝ) (v : ℝ → x.H.E)
    (hD₁ : ∀ᶠ L in atTop, 1 ≤ D L) (hD : subpower atTop id D 0)
    (hv : subpower atTop id (fun L => ‖v L‖) 0)
    (hvCut : ∀ᶠ L in atTop, boundedEnergy x (D L / L) (v L) ∧ finiteCount x N (v L)) :
    ∃ M : ℝ → ℝ, subpower atTop id M 0 ∧ ∀ᶠ L in atTop, ∀ inv : Bool,
      let U := if inv then f.radial.symm else f.radial
      x.F.energy.graphBound a ((x.F.scaling L).symm (U (v L) - v L)) (M L / L) := by
  let P (L : ℝ) := (1 + Real.log L)^b
  let M (L : ℝ) := (2^a*(1 + (D L)^a)*C*D L*P L*‖v L‖)
  have hDp := radialSubpower_rpow ha hD (hD₁.mono fun _ h => zero_le_one.trans h)
  have hDpa := radialSubpower_one_add_of_one_le hDp (hD₁.mono fun _ h => Real.one_le_rpow h ha)
  have hlog : subpower atTop id (fun L => 1 + Real.log L) 0 := by
    simpa only [one_mul] using affineLog_subpower (show (0 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num)
  have hP : subpower atTop id P 0 := by
    simp only [P, ← Real.rpow_natCast]
    exact radialSubpower_rpow (Nat.cast_nonneg _) hlog
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ h => by positivity [Real.log_nonneg h])
  refine ⟨M, radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const (2^a)) hDpa)
      (radialSubpower_const C)) hD) hP) hv, ?_⟩
  have hSmall : ∀ᶠ L : ℝ in atTop, (L ^ (-(1/2) : ℝ)) ≤ h₀ :=
    (tendsto_rpow_neg_atTop (show 0 < (1/2 : ℝ) by norm_num)).eventually
      (ge_mem_nhds h₀pos)
  filter_upwards [hvCut, hD₁, hD (1/2) (by norm_num), hSmall, eventually_ge_atTop (1 : ℝ)]
    with L hCut h₁ hDp' hS hL inv
  have hL₀ : 0 < L := by linarith
  have hDpos : 0 < D L := zero_lt_one.trans_le h₁
  have hDh : D L / L ≤ L^(-(1/2) : ℝ) := by
    rw [show L^(-(1/2) : ℝ) = L^(1/2 : ℝ)/L by rw [← Real.rpow_sub_one hL₀.ne']; congr 1; ring]
    exact div_le_div_of_nonneg_right (by simpa only [id_eq, zero_add, abs_of_pos hDpos] using hDp') hL₀.le
  have hDL : D L ≤ L := by
    calc
      _ = |D L| := (abs_of_pos hDpos).symm
      _ ≤ L^(1/2 : ℝ) := by simpa only [id_eq, zero_add] using hDp'
      _ ≤ L^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L
  have hlog' : |Real.log (D L/L)| ≤ Real.log L := by
    rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hDpos.le hL₀.le) ((div_le_one hL₀).mpr hDL)),
      Real.log_div hDpos.ne' hL₀.ne']
    linarith only [Real.log_nonneg h₁]
  obtain ⟨w, hw, hb⟩ := rareReturn_radial_fixedCount_comoving R S hF ha hL₀ hDpos
    h₀B (hDh.trans hS) hRate hCut.1 hCut.2 inv
  refine ⟨w, hw, hb.trans ?_⟩
  dsimp only [M, P]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |Real.log (D L/L)|)
    (add_le_add_right hlog' 1) b
  gcongr

end QG.Scalar.Fields
