import QG.Scalar.Scattering.LateTime.Angles.LateLabIntegralJet
import QG.Scalar.Scattering.LateTime.Angles.LateRowPrices

/-! Uniform Cartesian prices for a family of kernels. An angular
regularization can be chosen after the common leg margin δ is fixed.
The unmodified kernel is allowed whenever its exact row is smooth. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {ϑ : Cutoff} {m l n : ℕ}
    {S T : Set (KernelRS (2+m) (2+l))}

theorem LateRowApprox.mono {E ε ε' D D' : ℝ} {f : Shell n × Shell (2+l) → ℂ}
    (h : LateRowApprox c E ε D f) (h₀ : 0 ≤ ε) (hε : ε ≤ ε') (hD : D ≤ D') :
    LateRowApprox c E ε' D' f := by
  obtain ⟨δ,hδ,g,hg,hs,hj,he⟩ := h
  have hd := mul_le_mul_of_nonneg_right hD hδ.1.le
  exact ⟨δ,hδ,g,hg,hs,fun z => ⟨(hj z).1.trans hd,(hj z).2.trans hd⟩,
    he.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h₀ hε 2))⟩

def LateBandPrices (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (S : Set (KernelRS (2+m) (2+l))) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∃ e > (0 : ℝ),
    ∀ {E μ D : ℝ} {U : Sector (2+m+n)}, 0 < E → E ≤ e →
      μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → LateWaveJet c U E μ D →
      ∀ K ∈ S, ∀ (w t : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)),
        LateRowApprox c E (C*D*μ^7) (C*D/μ^b) (lateConservingRow c ϑ w t K a i j U)

theorem LateBandPrices.union (h : LateBandPrices c ϑ n S) (h' : LateBandPrices c ϑ n T) :
    LateBandPrices c ϑ n (S ∪ T) := by
  obtain ⟨a,A,hA,u,hu,h₁⟩ := h
  obtain ⟨b,B,hB,v,hv,h₂⟩ := h'
  refine ⟨a+b,A+B,add_nonneg hA hB,min u v,lt_min hu hv,?_⟩
  intro E μ D U hE hE' hμ hD hU K hk w t z i j
  have hle (C : ℝ) (hc : C ≤ A+B) : C*D*μ^7 ≤ (A+B)*D*μ^7 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hD) (pow_nonneg hμ.1.le _)
  rcases hk with hk | hk
  · have hAB := le_add_of_nonneg_right (a := A) hB
    exact (h₁ hE (hE'.trans (min_le_left _ _)) hμ hD hU K hk w t z i j).mono
      (by positivity [hμ.1]) (hle A hAB) (late_wave_price_mono hμ hD hA hAB (by omega))
  have hAB : B ≤ A+B := le_add_of_nonneg_left hA
  exact (h₂ hE (hE'.trans (min_le_right _ _)) hμ hD hU K hk w t z i j).mono
    (by positivity [hμ.1]) (hle B hAB) (late_wave_price_mono hμ hD hB hAB (by omega))

theorem LateBandPrices.rows {A : CollisionData} {d : Data} (h : LateBandPrices c ϑ n S)
    (hS : ∀ k, block d A c k (2+m) (2+l) ∈ S) : LateRowPrices A c ϑ d m l n := by
  obtain ⟨a,C,hC,e,he,h⟩ := h
  exact ⟨a,C,hC,e,he,fun hE hE' hμ hD hU k => h hE hE' hμ hD hU _ (hS k) (width d k)⟩

/-- A regularized kernel has the same physical support bounds, a chart
with polynomial first-derivative costs and an L² row error of order δ. -/
def LateLabFit (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (K : KernelRS (2+m) (2+l)) (κ δ e C J : ℝ) : Prop :=
  ∃ H : KernelRS (2+m) (2+l), LateLabFloor κ H ∧ LateLabChart H δ e J ∧
    (∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => H z.1 z.2 i j)) ∧
    ∀ {E μ D : ℝ} {U : Sector (2+m+n)}, 0 < E → E < e → μ ∈ Ioc (0 : ℝ) 1 →
      δ ≤ lateLegFloor c μ → 0 ≤ D → LateWaveJet c U E μ D →
      ∀ (w t : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)),
        (∫⁻ y, ENNReal.ofReal (‖lateConservingRow c ϑ w t K a i j U y -
            lateConservingRow c ϑ w t H a i j U y‖ ^ 2)
          ∂(volume : Measure (Shell n)).prod volume) ≤ ENNReal.ofReal ((C*D*δ)^2)

theorem late_lab_enlarge {δ C H : ℝ} {a b : ℕ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hC : 0 ≤ C) (hH : C ≤ H) (hab : a ≤ b) : C/δ^a ≤ H/δ^b :=
  div_le_div₀ (hC.trans hH) hH (pow_pos hδ.1 _) (pow_le_pow_of_le_one hδ.1.le hδ.2 hab)

set_option maxHeartbeats 850000 in
theorem late_lab_prices {κ e C : ℝ} {a : ℕ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) (he : e ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C)
    (h : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ K ∈ S, LateLabFit c ϑ n K κ δ e C (C/δ^a)) :
    LateBandPrices c ϑ n S := by
  obtain ⟨σ,hσ,hmargin⟩ := late_lab_support c hκ
  obtain ⟨b,H,hH,hjet⟩ := late_lab_integral_jet c ϑ m l n
  let d := a+b
  let L := 4*(H+C)^8/σ^(8*d+1)
  have hH₀ := zero_le_one.trans hH
  have hL : 0 ≤ L := by unfold L; positivity [hσ.1]
  refine ⟨16*(8*d+1),C+L,add_nonneg hC hL,min (e/2) c.hbar,
    lt_min (half_pos he.1) c.quantum,?_⟩
  intro E μ D U hE hE' hμ hD hU K hK w t z i j
  let δ := σ*μ^16
  let B := (H+C)/δ^d
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hσ.1 (pow_pos hμ.1 _),
    (mul_le_of_le_one_left (pow_nonneg hμ.1.le _) hσ.2).trans (pow_le_one₀ hμ.1.le hμ.2)⟩
  have hB : H/δ^b ≤ B := late_lab_enlarge hδ hH₀ (le_add_of_nonneg_right hC) (by unfold d; omega)
  have hB' : C/δ^a ≤ B := late_lab_enlarge hδ hC (le_add_of_nonneg_left hH₀) (by unfold d; omega)
  have hEe := (hE'.trans (min_le_left _ _)).trans_lt (half_lt_self he.1)
  obtain ⟨R,hfloor,hchart,hm,herr⟩ := h δ hδ K hK
  obtain ⟨hf,hs⟩ := hmargin μ hμ
  have hr (y) (hy : lateConservingRow c ϑ w t R z i j U y ≠ 0) :=
    hs hfloor (hEe.le.trans he.2) (hE'.trans (min_le_right _ _)) hU hy
  have hj := hjet hδ hμ hf hEe he.2 hD hB hB' hU hchart w t z i j (hm i j)
    (fun y hy => (hr y hy).1)
  have hprice : 4*D*B^8 ≤ (C+L)*D/μ^(16*(8*d+1))*δ := by
    calc
      _ = L*D/μ^(16*(8*d+1))*δ := by
        unfold B L δ
        rw [div_pow,← pow_mul, mul_pow, pow_mul μ 16, Nat.mul_comm d 8]
        field_simp [hσ.1.ne',hμ.1.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (late_wave_price_mono hμ hD hL
        (le_add_of_nonneg_left hC) le_rfl) hδ.1.le
  refine ⟨δ,hδ,lateConservingRow c ϑ w t R z i j U,contDiff_iff_contDiffAt.mpr
    (fun y => (hj y).1),fun y hy => (hr y hy).2,fun y => ((hj y).mono hprice).2,?_⟩
  refine (herr hE hEe hμ hf hD hU w t z i j).trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity [hδ.1]) ?_ _))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hD)
    ((mul_le_of_le_one_left (pow_nonneg hμ.1.le _) hσ.2).trans
      (pow_le_pow_of_le_one hμ.1.le hμ.2 (by decide))) hδ.1.le (by positivity)

theorem late_lab_exact (c : Constants) (ϑ : Cutoff) (n : ℕ) {κ e C : ℝ} {b : ℕ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) (he : e ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hfloor : ∀ K ∈ S, LateLabFloor κ K)
    (hm : ∀ K ∈ S, ∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (hc : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ K ∈ S, LateLabChart K δ e (C/δ^b)) :
    LateBandPrices c ϑ n S := by
  apply late_lab_prices (a:=b) hκ he hC
  intro δ hδ K hK
  refine ⟨K,hfloor _ hK,hc _ hδ _ hK,hm _ hK,?_⟩
  intros
  simp

end QG.Scalar.Scattering
