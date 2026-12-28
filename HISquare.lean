import HIBox
import HBPower

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HI
open Dimension ND Ref BP BL PR
variable {n m : ℕ} {s c t u v a b r y y' : ℝ} {f g : Space n → ℝ}

theorem small_gap (hs : 0 < 1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ob m s*c ≤ FP.dist s (HB.lawFn (m+1) s c) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with c hc hc'
  exact lower hs (show 0<c from hc).le (show c<1 from hc').le

theorem witness (hs : 0 < 1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ f : Space (m+2) → ℝ, Law s f ∧ V.errorV s f = ε ∧
      ob m s*((m+2:ℕ):ℝ)*Real.sqrt ε ≤ FP.dist s f :=
  HB.exact_witness hs (ob_pos hs).le (small_gap hs)

theorem sharp_lower (hn : 2 ≤ n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ B > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, B*Real.sqrt ε ≤ FP.modulus n s ε := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact HB.modulus_bound hs ⟨_,ob_pos hs,small_gap hs⟩

theorem no_faster (hn : 2 ≤ n) (hs : 0 < 1+(n:ℝ)*s)
    {p : ℝ} (hp : (1:ℝ)/2 < p) :
    ¬ FP.modulus n s =O[𝓝[>] (0:ℝ)] (fun ε => ε ^ p) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact HB.modulus_not_O hs ⟨_,ob_pos hs,small_gap hs⟩ hp

end Planar.HI
