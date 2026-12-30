import QG.Approximation.FiniteNets.ResolveLines
import QG.Approximation.FiniteNets.CellsTotal
import QG.Boson.Parity.Graphs

/-! Split the spectral cells by scalar sign on the fixed vectors of the canonical conjugation. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition QG.Boson

variable {H : Hilbert} {S : Sectors H} {E : Spectrum H} {t : ℝ} {x y : H.E}

def cellSign (b : Bool) : ℂ := if b then 1 else -1

theorem cellSign_mem (b) : cellSign b = 1 ∨ cellSign b = -1 := by
  cases b <;> simp [cellSign]

def sectorCell (S : Sectors H) (E : Spectrum H) (t : ℝ) (a : ℕ × Bool) :
    Submodule ℝ H.E where
  carrier := {x | InCell E t (a.1*t) x ∧ S.mate x = x ∧ S.sign x = cellSign a.2 • x}
  zero_mem' := by
    refine ⟨?_,map_zero S.mateEquiv,by rw [map_zero,smul_zero]⟩
    rw [cell_iff,smul_zero]
    exact graphMem.mpr (zero_mem _)
  add_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨hx.add hy,by rw [S.mate_add,hx',hy'],by rw [map_add,hx'',hy'',smul_add]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx',hx''⟩
    rw [← Complex.coe_smul]
    exact ⟨hx.smul _,by rw [S.mate_smul,hx',Complex.conj_ofReal],
      by rw [map_smul,hx'',smul_comm]⟩

private theorem sign_pair {b b' : Bool} (h : b ≠ b') (hx : S.sign x = cellSign b • x)
    (hy : S.sign y = cellSign b' • y) : ⟪x,y⟫_ℂ = 0 := by
  have he := S.sign.inner_map_map x y
  rw [hx,hy,inner_smul_left,inner_smul_right] at he
  cases b <;> cases b' <;> simp [cellSign] at h he
  all_goals linear_combination -he / 2

theorem sectorCell_split (S : Sectors H) (E : Spectrum H) (ht : 0 < t) :
    SplitLines (sectorCell S E t) := by
  constructor
  · rintro _ x ⟨_,hx,_⟩ y ⟨_,hy,_⟩
    rw [← S.anti,hx,hy]
  rintro ⟨i,b⟩ ⟨j,c⟩ h x ⟨hx,_,hs⟩ y ⟨hy,_,hr⟩
  by_cases he : i = j
  · exact sign_pair (fun h' => h (Prod.ext he h')) hs hr
  exact hx.orthogonal hy (mul_left_injective₀ ht.ne' |>.ne (Nat.cast_injective.ne he))

end QG.Approximation
