import JNFigure

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

open BL
variable {k : ℝ}

theorem intro_value (hk : 0 < k) :
    ∃ L : ℝ, Region 1 0 k (1/2) = Icc L (3/4) ∧
      |L-0.121784| ≤ 0.0000005 := by
  let w : Row := grid[39]'(by rw [cardinality];decide)
  obtain ⟨l,u,hr,hs,hl,_⟩ := figure hk (show w ∈ grid from List.getElem_mem _)
  change Region 1 0 k (↑(1:ℕ)*point 50000000000000) = Icc l u at hr
  change |l/↑(1:ℕ) - point 12178400000000| ≤ _ at hl
  norm_num [point,D] at hr hl
  obtain ⟨a,_,_,he⟩ := JI.interval_one hk (m:=1/2) (by constructor <;> norm_num)
  norm_num at he
  have hu : u = 3/4 := by
    have hx := hr.symm.trans he
    have hm := right_mem_Icc.mpr hs.le
    have hy := hx ▸ hm
    have hn : (Icc l u).Nonempty := ⟨u,hm⟩
    rw [hx,nonempty_Icc] at hn
    exact le_antisymm hy.2 ((hx.symm ▸ right_mem_Icc.mpr hn : (3:ℝ)/4 ∈ Icc l u).2)
  rw [hu] at hr
  exact ⟨l,hr,by norm_num;exact hl⟩

theorem caption_value (hk : 0 < k) :
    ∃ L U : ℝ, Region 4 0 k 2 = Icc L U ∧ L < U ∧
      |L-0.3251| < 0.00005 ∧ |U-3.4211| < 0.00005 := by
  let w : Row := grid[125]'(by rw [cardinality];decide)
  obtain ⟨l,u,hr,hs,hl,hu⟩ := figure hk (show w ∈ grid from List.getElem_mem _)
  change Region 4 0 k (↑(4:ℕ)*point 50000000000000) = Icc l u at hr
  change |l/↑(4:ℕ) - point 8127700000000| ≤ _ at hl
  change |u/↑(4:ℕ) - point 85528600000000| ≤ _ at hu
  norm_num [point,D,abs_le] at hr hl hu
  exact ⟨l,u,hr,hs,by rw [abs_lt]; constructor <;> linarith,
    by rw [abs_lt];constructor <;> linarith⟩

theorem chord {x y u v t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : |x-u| ≤ 1/2000000) (hy : |y-v| ≤ 1/2000000) :
    |((1-t)*x+t*y)-((1-t)*u+t*v)| ≤ 1/2000000 := by
  rw [show (1-t)*x+t*y-((1-t)*u+t*v) = (1-t)*(x-u)+t*(y-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

end Planar.JN
