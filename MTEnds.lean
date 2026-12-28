import MTEntropy

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {n k : ℕ} {x s : ℝ}
open BP Ref Dimension ND
variable {q : ℕ → ℝ} {f g : Space n → ℝ}

theorem map_end {D : Set ℝ} {F : ℝ → ℝ} (hp : D ⊆ Ioi 0) (hx : x ∈ D)
    (hd : StrictMonoOn F (Ioi 0) ∨ StrictAntiOn F (Ioi 0)) :
    (IsLeast (F '' D) (F x) ∨ IsGreatest (F '' D) (F x)) ↔
    (IsLeast D x ∨ IsGreatest D x) := by
  have hx' := hp hx
  have h' := mem_image_of_mem F hx
  simp only [IsLeast,IsGreatest,lowerBounds,upperBounds,hx,h',true_and,mem_setOf_eq,
    Set.forall_mem_image]
  rcases hd with h|h
  · exact or_congr (forall_congr' fun _ => forall_congr' fun hy => h.le_iff_le hx' (hp hy))
      (forall_congr' fun _ => forall_congr' fun hy => h.le_iff_le (hp hy) hx')
  rw [or_comm]
  exact or_congr (forall_congr' fun _ => forall_congr' fun hy => h.le_iff_le (hp hy) hx')
    (forall_congr' fun _ => forall_congr' fun hy => h.le_iff_le hx' (hp hy))

theorem entropy_extremal_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (hg : g ∈ family s f q k) :
    (IsLeast ((fun u => entropy u (q k)) '' family s f q k) (entropy g (q k)) ∨
     IsGreatest ((fun u => entropy u (q k)) '' family s f q k) (entropy g (q k))) ↔
      ∃ j b, Spline (interval s) (radius s g) j b ∧ j ≤ k+1 := by
  have ho := hq.good k (Nat.lt_succ_self _)
  have h := system hn hs hq
  have hR := (family_iff hf hg.1 hn hs hg.2.1 hq).mp hg
  have hd := (convert_dir (max_lt_iff.mp ho).1 (M f)).imp And.right And.right
  rw [entropy_image hf hn hs hq,law_entropy hg.1 hn hs ho,hg.2.1]
  refine (map_end (D:=value n s q (k+1) '' profiles s f q k)
    (x:=value n s q (k+1) (radius s g)) ?_ ⟨_,hR,rfl⟩ hd).trans
    (extremal_iff (m:=fun i => value n s q i (radius s f)) h (Nat.succ_pos k) (law_value hf hn q) hR)
  rintro _ ⟨R,hr,rfl⟩
  exact value_pos hn hs hq hr.1 ((hr.2 0 (Nat.succ_pos k)).trans (law_value hf hn q)) le_rfl

end Planar.MT
