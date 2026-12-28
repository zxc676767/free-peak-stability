import MTConvert
import MTPowerRep
import TLRealize
import TLCrossValue
import TUPaper
import TFReduction

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


def ratio (n : ℕ) (s a : ℝ) := (1 - TL.F n s (TL.b n s a)) / TL.loss n s a

def best (n : ℕ) (s : ℝ) := sSup (ratio n s '' insert 0 (interval s))

theorem ratio_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (interval s)) :
    TF.quotient (interval s) n (weight s) (time s) a = ratio n s a :=
  TL.quotient_eq hn hs ha

theorem maximum (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    IsGreatest (ratio n s '' insert 0 (interval s)) (best n s) := by
  obtain ⟨a,ha,hm⟩ := (model hn hs).quotient_max (time_large s)
  have h : IsGreatest (ratio n s '' insert 0 (interval s)) (ratio n s a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [← ratio_eq hn hs hx,← ratio_eq hn hs ha]
    exact hm x hx
  unfold best
  rwa [h.csSup_eq]

theorem quot_le (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (interval s)) :
    TF.quotient (interval s) n (weight s) (time s) a ≤ best n s := by
  rw [ratio_eq hn hs ha]
  exact (maximum hn hs).2 ⟨_,ha,rfl⟩

theorem best_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < best n s :=
  lt_of_lt_of_le ((model hn hs).quotient_pos (mem_insert _ _)) (quot_le hn hs (mem_insert _ _))

theorem clip_bound (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (a : ℝ) (ha : a ∈ insert 0 (interval s)) :
    TF.D (interval s) n (weight s) (TF.U (interval s) n (weight s) a) ≤
      best n s * TF.d (interval s) n (weight s) (time s) (TF.U (interval s) n (weight s) a) :=
  (div_le_iff₀ ((model hn hs).d_pos ha)).mp (quot_le hn hs ha)

theorem clip_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (interval s)) :
    TF.D (interval s) n (weight s) (TF.U (interval s) n (weight s) a) =
      best n s * TF.d (interval s) n (weight s) (time s) (TF.U (interval s) n (weight s) a) ↔
    ratio n s a = best n s := by
  rw [← ratio_eq hn hs ha,TF.quotient,div_eq_iff ((model hn hs).d_pos ha).ne']

end Planar.TS
