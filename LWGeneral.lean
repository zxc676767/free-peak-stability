import LWNormalize

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

/-- Arbitrary volumes and a common translation for all weights. Independent
normalization of each body is necessary to compare unequal radii. -/
theorem unequal (hn : 0<n) (h : JS.QuantitativeBM n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      ∃ w, ∀ t∈Icc (0:ℝ) 1,
        min (t*rad A) ((1-t)*rad B)*(delta (shell (unit A) w 1) (unit B))^2 ≤
          K*(rad (JS.mix A B t)-scale A B t) := by
  obtain ⟨K,hK,hq⟩ := root_weighted hn h
  refine ⟨K,hK,?_⟩
  intro A B ha hb
  obtain ⟨w,hd⟩ := hq _ _ (unit_solid ha) (unit_solid hb)
    (unit_volume hn ha) (unit_volume hn hb)
  refine ⟨w,?_⟩
  intro t ht
  have h₁ := mul_le_mul_of_nonneg_left (hd _ (ratio_mem ha hb ht)) (scale_pos ha hb ht).le
  rw [← mul_assoc,ratio_min ha hb ht] at h₁
  rw [expand_rad hn ha hb ht]
  exact h₁.trans_eq (by ring)

theorem growth (hn : 0<n) (ha : 0≤a) (hb : a≤b) :
    (n:ℝ)*a^(n-1)*(b-a) ≤ b^n-a^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with h|h
    · subst n;norm_num
    have hm := mul_le_mul_of_nonneg_left (ih h) ha
    have hl := pow_le_pow_left₀ ha hb n
    have hh := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hb)
    rw [← mul_assoc,mul_left_comm a,
      ← pow_succ',Nat.sub_add_cancel h] at hm
    rw [Nat.cast_succ,Nat.add_sub_cancel,pow_succ b,pow_succ a]
    linarith only [hm,hh]

theorem scale_le_rad (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    scale A B t ≤ rad (JS.mix A B t) :=
  ND.bm hn ha.compact hb.compact (mix_compact ha hb t)
    ha.convex hb.convex (mix_convex ha hb t) ha.pos hb.pos ht.1
    (sub_nonneg.mpr ht.2) (by ring)
    (fun _ hx _ hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))

theorem unequal_volume (hn : 0<n) (h : JS.QuantitativeBM n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      ∃ w, ∀ t∈Icc (0:ℝ) 1,
        (n:ℝ)*(scale A B t)^(n-1)*min (t*rad A) ((1-t)*rad B)*
          (delta (shell (unit A) w 1) (unit B))^2 ≤
        K*(volume.real (JS.mix A B t)-(scale A B t)^n) := by
  obtain ⟨K,hK,hq⟩ := unequal hn h
  refine ⟨K,hK,?_⟩
  intro A B ha hb
  obtain ⟨w,hd⟩ := hq A B ha hb
  refine ⟨w,?_⟩
  intro t ht
  have hp := scale_pos ha hb ht
  have hg := growth hn hp.le (scale_le_rad hn ha hb ht)
  rw [rad_pow _ hn] at hg
  have hl := mul_le_mul_of_nonneg_left (hd t ht)
    (show 0≤(n:ℝ)*(scale A B t)^(n-1) by positivity)
  rw [← mul_assoc,mul_left_comm _ K] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hg hK.le)

end Planar.LW
