import OKUniformCompact

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ} {K : Set ℝ}

theorem transfer_local (hs : 0<1+2*s) (hu : 0<u)
    (ht : ∀ᶠ q in around u, direct s q.1 q.2 < r) :
    ∀ᶠ q in around u, ratio s q.1 q.2 < r := by
  filter_upwards [joint_gap hs hu,(choose_joint hs hu).eventually ht] with q hq h
  rwa [hq]

theorem lift_closed (hs : 0<1+2*s) (hr : 0<r) (hk : IsClosed K)
    (h : ∀ u∈K, 0<u → ∃ a, a<r ∧ ∀ᶠ q in around u, direct s q.1 q.2 < a) :
    ∃ a, a<r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u∈K, 0<u → ratio s u ε < a := by
  obtain ⟨t,ht,he⟩ := tails hs (half_pos hr)
  have hh : IsCompact (Icc t t⁻¹ ∩ K) := isCompact_Icc.inter_right hk
  obtain ⟨a,ha,hf⟩ := lift_compact hh s r (fun u hu => by
    have hp := ht.trans_le hu.1.1
    obtain ⟨a,ha,hx⟩ := h u hu.2 hp
    exact ⟨a,ha,transfer_local hs hp hx⟩)
  refine ⟨max (r/2) a,max_lt (half_lt_self hr) ha,?_⟩
  filter_upwards [he,hf] with ε he hf
  intro u hK hu
  by_cases ht : u∈Icc t t⁻¹
  · exact lt_max_of_lt_right (hf u ⟨ht,hK⟩)
  exact lt_max_of_lt_left (he u hu ht)

theorem positive (hs : 0<1+2*s) (hp : LX.Peak F L c) : 0<sharp s F L c :=
  mul_pos (by positivity) hp.2.1

theorem uniform_upper (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : sharp s F L c < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u>0, ratio s u ε < r := by
  obtain ⟨a,ha,hb⟩ := exists_between hr
  obtain ⟨b,hle,he⟩ := lift_closed hs ((positive hs hp).trans hr) isClosed_univ
    (fun _ _ hu => ⟨a,hb,joint_upper hs hq hp hu ha⟩)
  exact he.mono fun _ hh u hu => (hh u (mem_univ _) hu).trans hle

theorem uniform_gap (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hk : IsOpen K) (hi : interval F L c ⊆ K) :
    ∃ r, r<sharp s F L c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u>0, u∉K → ratio s u ε < r := by
  obtain ⟨r,hr,he⟩ := lift_closed hs (positive hs hp) hk.isClosed_compl
    (fun u hu h => strict_joint hs hq hp h (fun hx => hu (hi hx)))
  exact ⟨r,hr,he.mono fun _ hh u hu h => hh u h hu⟩

end Planar.OK
