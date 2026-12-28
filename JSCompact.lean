import JSProbe

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem compact (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (ha : 0<a) (hau : a≤u) (huv : u<v) (hvb : v≤b) :
    ∃ A > 0, ∀ {F G}, Cross s u v F G → ∀ x ∈ Icc a b,
       |G x^n-F x^n| ≤ A*delta n u v F G := by
  have hu := ha.trans_le hau
  have hb := (hu.trans huv).trans_le hvb
  obtain ⟨l,hl,hl'⟩ := exists_between huv
  obtain ⟨r,hr,hr'⟩ := exists_between hl'
  let d := min (T s l-T s u) (T s v-T s r)
  have hd : 0<d := lt_min (sub_pos.mpr (T_strict s hl)) (sub_pos.mpr (T_strict s hr'))
  have hk := div_pos (sub_pos.mpr (T_strict s huv)) hd
  obtain ⟨A,hA,hA'⟩ := estimate_probe hn hs u v hvb (half_pos ha) hb (half_lt_self ha) one_pos
    (fun _ hz => ⟨(hz.2.trans_le hau).ne, ((hz.2.trans_le hau).trans huv).ne⟩)
  obtain ⟨B,hB,hB'⟩ := estimate_probe hn hs u v hvb (hu.trans hl) hb hr hk
    (fun _ hz => ⟨(hl.trans hz.1).ne', (hz.2.trans hr').ne⟩)
  obtain ⟨C,hC,hC'⟩ := estimate_probe hn hs u v hvb hb hb (lt_add_one b) one_pos
    (fun _ hz => ⟨((huv.trans_le hvb).trans hz.1).ne', (hvb.trans_lt hz.1).ne'⟩)
  refine ⟨A+B+C,by positivity,?_⟩
  intro F G H x hx
  have hy : x ∈ Ioc (0:ℝ) b := ⟨ha.trans_le hx.1,hx.2⟩
  rcases lt_or_ge x u with e|e
  · refine le_trans (hA' H x hy ?_) (mul_le_mul_of_nonneg_right (by linarith)
      (delta_nn n u v F G))
    intro z hz
    rw [one_mul]
    exact H.probe_lo ((half_pos ha).trans hz.1) (hz.2.trans_le hx.1) e
  rcases le_or_gt x v with f|f
  · refine le_trans (hB' H x hy ?_) (mul_le_mul_of_nonneg_right (by linarith)
      (delta_nn n u v F G))
    intro z hz
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d]
    exact H.probe_mid e f hl hr' hz
  refine le_trans (hC' H x hy ?_) (mul_le_mul_of_nonneg_right (by linarith)
    (delta_nn n u v F G))
  intro z hz
  rw [one_mul]
  exact H.probe_hi f (hx.2.trans_lt hz.1)

end Planar.JS
