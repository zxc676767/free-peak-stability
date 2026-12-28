import KTBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KT
open Dimension ND BP Ref CX
variable {n : ℕ} {s u v a b l r x y d c t k L δ : ℝ}
  {A B C : Set (Space n)} {f : Space n → ℝ}


open BL HG

theorem nested (hA : IsCompact A) (hB : IsCompact B) (h : A ⊆ B ∨ B ⊆ A) :
    delta A B ≤ |volume.real A-volume.real B| := by
  have aux {U V : Set (Space n)} (hU : IsCompact U) (hV : IsCompact V) (hs : U ⊆ V) :
      delta U V ≤ |volume.real U-volume.real V| := by
    simpa [Set.diff_eq_empty.mpr hs] using delta_volume hU hV
  rcases h with h|h
  · exact aux hA hB h
  rw [delta_symm,abs_sub_comm]
  exact aux hB hA h

theorem remove_dilation (hA : PR.Solid A) (hB : PR.Solid B)
    (ha : volume.real A=1) (hb : volume.real B=1) (z : Space n) (hd : 0<d) :
    ∃ w, delta (shell A w 1) B ≤ 2*volume.real (A \ shell B z d)+2*|d^n-1| := by
  obtain ⟨p,hp⟩ := hB.nonempty
  let W := (fun x => -p+x) '' B
  have hW : PR.Solid W := hB.translate (-p)
  have hw : 0 ∈ W := ⟨p,hp,neg_add_cancel _⟩
  let t := z+d • p
  have hd' : shell B z d = shell W t d := by
    simp only [W,t,shell,image_image,smul_add,smul_neg,← add_assoc,add_neg_cancel_right]
  have h1 : shell B (t-p) 1 = shell W t 1 := by
    simp only [W,shell,image_image,one_smul,sub_eq_add_neg,add_assoc]
  have hi : shell B z d ⊆ shell B (t-p) 1 ∨ shell B (t-p) 1 ⊆ shell B z d := by
    rw [hd',h1]
    rcases le_total d 1 with h|h
    · exact Or.inl (shell_mono hW hw hd h)
    exact Or.inr (shell_mono hW hw one_pos h)
  have hh := add_le_add (delta_volume hA.compact (shell_compact hB z d))
    (nested (shell_compact hB z d) (shell_compact hB (t-p) 1) hi)
  rw [shell_vol B z hd.le,shell_vol B (t-p) zero_le_one,hb,ha,mul_one,one_pow,mul_one,
    abs_sub_comm (1:ℝ)] at hh
  have ht := (delta_triangle hA.compact (shell_compact hB z d)
    (shell_compact hB (t-p) 1)).trans hh
  refine ⟨-(t-p),?_⟩
  have he := delta_shell A (shell B (t-p) 1) (-(t-p)) one_pos
  rw [JS.shell_double,neg_add_cancel,show shell B 0 1=B by simp [shell],one_pow,one_mul] at he
  rw [he]
  linarith only [ht]

end Planar.KT
