import JPFull
import JGPrefix
import JGPositive

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

variable {C : ℝ}

def PrefixEstimate (C : ℝ) : Prop := ∀ (n k : ℕ) (h : k ≤ n), 0 < k →
    |JG.var h - ((k:ℝ)-JH.δ n*k^2/n)| ≤ C * Real.sqrt k

theorem all_parts (h : Rate r β) (hc : 0 < C) (H : PrefixEstimate C)
    (ht : 0 < t) (ht' : t ≤ r*width j) :
    let M := initial r β (offset r j+t)
    ∃ p, Density M p ∧ 0 < variance M p ∧
      |variance M p - β*(offset r j+t:ℕ)| ≤ (C+r)*Real.sqrt (offset r j+t:ℕ) := by
  let k := groups r t
  have hk : 0 < k := groups_pos h.r_pos ht
  have hw := width_pos j
  have hl : k ≤ width j := groups_le h.r_pos ht'
  letI := JG.law_prob hw hl
  obtain ⟨R,g⟩ := past h j
  have f := append h ht' g (part_cert h hw ht' add_law (density_cert (JG.density hw hl)))
  obtain ⟨p,hp,hv,_⟩ := f.realize
  refine ⟨p,hp,?_,?_⟩
  · rw [hv]
    have hb : 0 ≤ before r β (width j) t :=
      Finset.sum_nonneg (s:=Finset.range (other r t)) fun i _ => (weight_good h hw i).1.le
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.pos.le (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg (JG.var_pos hw hk hl) hb)
  · rw [hv,← JG.var,Nat.cast_add,mul_add,add_sub_add_left_eq_sub]
    have hm : Real.sqrt k ≤ Real.sqrt ((offset r j+t:ℕ):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (groups_le_self h.r_pos ht).trans (Nat.le_add_left t _))
    have hb : 1 ≤ Real.sqrt ((offset r j+t:ℕ):ℝ) := by
      rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ offset r j+t by omega))
    have hi := (H _ _ hl hk).trans (mul_le_mul_of_nonneg_left hm hc.le)
    have he := (adjust h hw ht ht').trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hb)
    rw [abs_le] at hi he ⊢
    simp only [k,Nat.cast_add] at hi he ⊢
    constructor <;> linarith only [hi,he]

theorem build_series (h : Rate r β) :
    ∃ (p : Family) (C : ℝ), Series (path r β) p ∧ 0 < C ∧
      ∀ n : ℕ, 0 < n → |varN (path r β) p n - β*n| ≤ C * Real.sqrt n := by
  obtain ⟨C,hc,H⟩ := JG.prefix_bound
  have hex (n : ℕ) :
      let M := initial r β n
      ∃ p, Density M p ∧ (0 < n →
        0 < variance M p ∧ |variance M p - β*n| ≤ (C+r)*Real.sqrt n) := by
    by_cases hn : 0 < n
    · obtain ⟨j,⟨hj,hj'⟩,_⟩ := offset_index h.r_pos hn
      rw [offset_succ] at hj'
      have e := all_parts (j:=j) h hc H (show 0 < n - offset r j by omega) (by omega)
      dsimp only at e
      rw [Nat.add_sub_of_le hj.le] at e
      obtain ⟨p,hp,hh⟩ := e
      exact ⟨p,hp,fun _ => hh⟩
    have hn' : n = 0 := by omega
    subst n
    dsimp only
    rw [empty_initial h]
    obtain ⟨p,hp,_⟩ := void.realize
    exact ⟨p,hp,fun e => (hn e).elim⟩
  dsimp only at hex
  choose p hp hq using hex
  exact ⟨p,C+r,⟨path_prob h,hp,fun n hn => (hq n hn).1⟩,by positivity,fun n hn => (hq n hn).2⟩

end Planar.JP
