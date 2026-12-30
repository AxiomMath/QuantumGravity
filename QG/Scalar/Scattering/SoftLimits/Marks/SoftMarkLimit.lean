import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEnvelope
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOscillation
import QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkResidue

/-! Norm decay on both connected pair contractions. Only the first
vertex needs a fast scaled date. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private spinIntegral_le_sector from QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry

variable {c : Constants} {P Q : Set (Shell 2)} {F : Set (Sector 2)}
    {a : ℕ → ℝ} {u v : ℕ → Sector 2}

private theorem softMark_output (τ : Equiv.Perm (Fin 2)) (l : Spins 2)
    {v : Sector 2} (hv : supported Q v) (ho : Ordered (cartesian c v))
    (hn : normSector (cartesian c v) ≤ 1) :
    let g := fun q : Shell 2 => cartesian c v (q ∘ τ) l
    MemLp g 2 volume ∧ (∫ q, ‖g q‖^2) ≤ 1 ∧
      ∀ᵐ q ∂volume, c.hbar • q ∉ permutedShellSet Q → g q = 0 := by
  intro g
  have hτ := shell_perm_preserving τ
  have hemb : MeasurableEmbedding (fun q : Shell 2 => q ∘ τ) := by
    rw [← show ⇑(shellPermHomeomorph τ) = fun k : Shell 2 => k ∘ τ from
      funext (shellPermHomeomorph_apply τ)]
    exact (shellPermHomeomorph τ).measurableEmbedding
  refine ⟨(ho.1 l).comp_measurePreserving hτ,?_,?_⟩
  · have he := hτ.integral_comp hemb
      (fun q => ‖cartesian c v q l‖^2)
    have hsq := pow_le_pow_left₀ (show 0 ≤ normSector (cartesian c v) from Real.sqrt_nonneg _) hn 2
    rw [normSector,Real.sq_sqrt (sectorInner_diag_nonneg _),one_pow] at hsq
    exact he.trans_le ((spinIntegral_le_sector ho.1 l).trans hsq)
  · filter_upwards [hτ.quasiMeasurePreserving.ae (softMark_supported hv ho).2] with q hq h
    exact congrFun (hq (fun he => h ⟨τ,he⟩)) l

/-- In either channel, the normalized pairing tends to zero for every
sequence in the ordered unit ball. No control of the ratio of dates
or lower bound on the spatial total is needed. -/
theorem softMark_entry_limit (cross : Bool) (X Y : SoftMarkArrow) (D : RareGapCut)
    (σ τ : Equiv.Perm (Fin 2)) (i l : Spins 2)
    (hard : Hard P Q) (hF : SmoothPackets c F P)
    (ha : Tendsto a atTop (𝓝[>] 0)) (ha' : ∀ j, 0 < a j)
    (hu : ∀ j, u j ∈ F) (hv : ∀ j, supported Q (v j))
    (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (r s : ℕ → ℝ) (hr : Tendsto (fun j => |a j * r j|) atTop atTop) :
    Tendsto (fun j => softMarkEntry cross X Y c D σ τ i l j 1 (r j) (s j)
      (rescalePacket (a j) (u j)) (rescalePacket (a j) (v j)) / (a j : ℂ)^2) atTop (𝓝 0) := by
  obtain ⟨hm,M,hM,hb⟩ := softMark_envelope cross X Y D σ i hard hF ha hu
  have hg (j) := softMark_output τ l (hv j)
    (hard_cartesian c hard (hF.1 _ (hu j)).1 (hv j)).2 (hn j)
  have h := softMark_oscillation cross (fun j => a j * r j) (fun j => a j * s j)
    hr _ hm hM hb _ (fun j => (hg j).1) (fun j => (hg j).2.1)
  refine h.congr fun j => ?_
  rw [softMark_dilate cross X Y c D σ τ i l j (ha' j),softMarkEntry]
  apply integral_congr_ae
  filter_upwards [(hg j).2.2] with q hq
  by_cases hq' : c.hbar • q ∈ permutedShellSet Q
  · simp only [indicator_of_mem (show q ∈ {q | c.hbar • q ∈ permutedShellSet Q} from hq'),one_mul]
  · simp only [hq hq',map_zero,zero_mul]

end QG.Scalar.Scattering
