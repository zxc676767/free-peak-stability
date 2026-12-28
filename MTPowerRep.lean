import MTPower

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


def rootI (n : ℕ) (I : Set ℝ) := {z : ℝ | 0 < z ∧ z^((n:ℝ)⁻¹) ∈ I}

theorem root_mem (hd : Dom I) (hn : 0 < n) (hx : x ∈ I) : x^n ∈ rootI n I :=
  ⟨pow_pos (hd.pos _ hx) _,by rwa [Real.pow_rpow_inv_natCast (hd.pos _ hx).le hn.ne']⟩

theorem root_dom (hd : Dom I) (hn : 0 < n) : Dom (rootI n I) := by
  obtain ⟨t,ht⟩ := hd.nonempty
  refine ⟨⟨_,root_mem hd hn ht⟩,fun _ h => h.1,?_,?_⟩
  · intro a b hb ha he
    exact ⟨ha,hd.lower hb.2 (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le he (by positivity))⟩
  exact isOpen_Ioi.inter (hd.isOpen.preimage (show Continuous
    (fun z : ℝ => z^((n:ℝ)⁻¹)) from continuous_id'.rpow_const (fun _ => Or.inr (by positivity))))

theorem power_adm (hd : Dom I) (hn : 0 < n) (hr : Adm I R) :
    Adm (rootI n I) (fun z => R (z^((n:ℝ)⁻¹)) ^ n) := by
  have hd' := root_dom hd hn
  have hp : 0 < (n:ℝ)⁻¹ := by positivity
  refine ⟨fun z hz => pow_nonneg (hr.nn _ hz.2) _,?_,
    concaveOn_of_slope_anti_adjacent hd'.convex ?_⟩
  · intro a ha b hb e
    exact pow_le_pow_left₀ (hr.nn _ ha.2) (hr.mono ha.2 hb.2
      (Real.rpow_le_rpow ha.1.le e hp.le)) _
  intro a b c ha hc hab hbc
  have by' := ha.1.trans hab
  have h := power_slope hd hr hn ha.2 hc.2 (Real.rpow_lt_rpow ha.1.le hab hp)
    (Real.rpow_lt_rpow by'.le hbc hp)
  rwa [Real.rpow_inv_natCast_pow ha.1.le hn.ne',Real.rpow_inv_natCast_pow by'.le hn.ne',
    Real.rpow_inv_natCast_pow hc.1.le hn.ne'] at h

theorem power_rep (hd : Dom I) (hn : 0 < n) (hr : Adm I R) : TF.Rep I n R := by
  obtain ⟨α,β,a,hα,hβ,hm,ha,he⟩ := (power_adm hd hn hr).represent (root_dom hd hn)
  have hp : 0 < (n:ℝ)⁻¹ := by positivity
  refine ⟨α,β,fun u => (a u)^((n:ℝ)⁻¹),hα,hβ,hm.pow_const _,?_,?_⟩
  · intro u
    rcases ha u with e|e
    · left;simp only [e,Real.zero_rpow hp.ne']
    exact Or.inr e.2
  intro t ht
  have hn' : ∀ u, 0 ≤ a u := fun u => (ha u).elim (fun e => e.ge) (fun e => e.1.le)
  have e := he _ (root_mem hd hn ht)
  rw [Real.pow_rpow_inv_natCast (hd.pos _ ht).le hn.ne'] at e
  simpa only [Real.rpow_inv_natCast_pow (hn' _) hn.ne'] using e

end Planar.MT
