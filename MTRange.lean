import MTInterval
import MTCompare

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {m : ℕ → ℝ}

theorem extremal_iff (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    (hR : R ∈ fiber I n w η k m) :
    (IsLeast (values I n w η k m) (mom I n w (η k) R) ∨
      IsGreatest (values I n w η k m) (mom I n w (η k) R)) ↔
    ∃ j b, Spline I R j b ∧ j ≤ k := by
  constructor
  · intro he
    apply boundary_spline h hk hm hR
    intro hi
    have hc := compact h hk hm
    have hn : (values I n w η k m).Nonempty := ⟨_,R,hR,rfl⟩
    rcases he with he | he
    · obtain ⟨_,hu⟩ := hc.exists_isGreatest hn
      exact lt_irrefl _ (between_interior he hu hi).1
    obtain ⟨_,hl⟩ := hc.exists_isLeast hn
    exact lt_irrefl _ (between_interior hl he hi).2
  rintro ⟨j,b,hs,hj⟩
  exact spline_endpoint h hR hs hj

theorem singleton_iff (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    (hR : R ∈ fiber I n w η k m) :
    (values I n w η k m).Subsingleton ↔ ∃ j b, Spline I R j b ∧ j < k := by
  constructor
  · intro he
    rcases interior_or_low h hk hm hR with ⟨x,hx⟩|hs
    · have ha := interior_subset hx
      have hl : IsLeast (values I n w η k m) x := ⟨ha,fun _ e => (he ha e).le⟩
      have hu : IsGreatest (values I n w η k m) x := ⟨ha,fun _ e => (he ha e).ge⟩
      exact (lt_irrefl _ (between_interior hl hu hx).1).elim
    exact hs
  rintro ⟨j,b,hs,hj⟩ _ ⟨S,hS,rfl⟩ _ ⟨T,hT,rfl⟩
  have he := low_unique h hR hs hj
  exact mom_congr h ((he _ hS).trans (he _ hT).symm) k

theorem moment_range (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    {a b : ℝ} (hl : IsLeast (values I n w η k m) a)
    (hu : IsGreatest (values I n w η k m) b) :
    values I n w η k m = Icc a b := by
  by_cases he : (values I n w η k m).Subsingleton
  · have hab := he hl.1 hu.1
    subst b
    rw [Icc_self]
    exact Subset.antisymm (fun _ hy => he hy hl.1) (singleton_subset_iff.mpr hl.1)
  apply no_gaps (compact h hk hm) hl hu
  · obtain ⟨R,hR,_⟩ := hl.1
    exact (interior_or_low h hk hm hR).resolve_right (mt (singleton_iff h hk hm hR).mpr he)
  rintro _ ⟨R,hR,rfl⟩ ha hb
  by_contra hn
  obtain ⟨j,d,hs,hj⟩ := boundary_spline h hk hm hR hn
  rcases spline_endpoint h hR hs hj with e|e
  · exact not_le.mpr ha (e.2 hl.1)
  exact not_le.mpr hb (e.2 hu.1)

end Planar.MT
