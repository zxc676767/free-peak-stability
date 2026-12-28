import MTPair

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {m : ℕ → ℝ}

/-- The constrained moment theorem. The first alternative is the singleton fiber.
In the second the two witnesses work simultaneously for every completion. -/
theorem constrained (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    (hf : (fiber I n w η k m).Nonempty) :
    IsCompact (values I n w η k m) ∧
    ((∃ S ∈ fiber I n w η k m, (∃ j b, Spline I S j b ∧ j < k) ∧
        (∀ R ∈ fiber I n w η k m, EqOn R S I) ∧
        values I n w η k m = {mom I n w (η k) S}) ∨
     ∃ S T, Bounds I (fiber I n w η k m) (mom I n w (η k)) S T ∧
        mom I n w (η k) S < mom I n w (η k) T ∧
        (∃ b : Bool, Spline I S k b ∧ Spline I T k (!b)) ∧
        ∀ η' : ℕ → ℝ → ℝ, System I n w η' k → (∀ i < k, η' i = η i) →
          Ends I (fiber I n w η k m) (mom I n w (η' k)) S T) := by
  have hc := compact h hk hm
  refine ⟨hc,?_⟩
  have hv : (values I n w η k m).Nonempty := hf.image _
  obtain ⟨a,ha⟩ := hc.exists_isLeast hv
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hv
  obtain ⟨S,hS,rfl⟩ := ha.1
  obtain ⟨T,hT,rfl⟩ := hb.1
  rcases (ha.2 hb.1).eq_or_lt with e|e
  · left
    have he := moment_range h hk hm ha hb
    rw [← e,Icc_self] at he
    have hs := (singleton_iff h hk hm hS).mp (by rw [he];exact subsingleton_singleton)
    obtain ⟨j,d,hsp,hj⟩ := hs
    exact ⟨S,hS,⟨j,d,hsp,hj⟩,low_unique h hS hsp hj,he⟩
  right
  have hs := (extremal_iff h hk hm hS).mp (Or.inl ha)
  have ht := (extremal_iff h hk hm hT).mp (Or.inr hb)
  have hn : ¬ EqOn S T I := fun hx => e.ne (mom_congr h hx k)
  refine ⟨S,T,pair_bounds h hk hm hS hT hs ht e,e,?_,
    fun _ h' he => completion h' hk hm he hS hT hs ht hn⟩
  obtain ⟨j,u,hu,hj⟩ := hs
  obtain ⟨i,v,hv',hi⟩ := ht
  obtain ⟨o,ho⟩ := sign h
  obtain ⟨rfl,eu⟩ := ho hT.1 hS.1 hu hj (fun hx => hn hx.symm)
    (fun l hl => (hT.2 l hl).trans (hS.2 l hl).symm)
  obtain ⟨ei,ev⟩ := ho hS.1 hT.1 hv' hi hn
    (fun l hl => (hS.2 l hl).trans (hT.2 l hl).symm)
  have eu' : u = o := by
    by_contra hh
    rw [if_neg hh] at eu
    exact e.asymm eu
  have ev' : v ≠ o := by
    intro hh
    rw [if_pos hh] at ev
    exact e.asymm ev
  have ep : (!u) = v := by
    rw [eu']
    cases o <;> cases v <;> first | rfl | exact (ev' rfl).elim
  exact ⟨u,hu,by rw [ep,← ei];exact hv'⟩

end Planar.MT
