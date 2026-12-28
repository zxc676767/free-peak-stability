import LXDirection
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}


variable {h : ι → Set (Space 2) → ℝ}

theorem equality [L.NeBot] (hd : Data L K h) (hp : Part K P) (hm : 0<M)
    (hl : length K P ≤ M) :
    Tendsto (fun i => h i P) L (𝓝 M) ↔
      volume.real P=(mixed K P)^2-M^2 ∧
      ∀ Q, Part K Q → Tendsto (fun i => h i Q) L (𝓝 (cross K P Q/M)) := by
  have hs := length_sq hd.compact hd.unit hp.1
  constructor
  · intro ht
    have he : length K P=M := by
      refine hl.antisymm ?_
      by_contra! hh
      obtain ⟨b,hb,hb'⟩ := exists_between hh
      obtain ⟨R,hR,hP⟩ := hp.test hd.compact
      obtain ⟨i,hi,hi'⟩ := ((hd.bound P hp.1 R hR hP b hb).and
        (ht.eventually_const_lt hb')).exists
      exact (not_le.mpr hi') ((le_abs_self _).trans hi.le)
    exact ⟨by rw [he] at hs;linarith only [hs],fun _ => hd.direction hp hm he ht⟩
  rintro ⟨he,ht⟩
  have ha : cross K P P/M=M := by
    rw [cross,diagonal hp.1,he,div_eq_iff hm.ne']
    ring
  simpa only [ha] using ht P hp

theorem minimum_square (hp : 0≤p) (hg : 0≤g) (hk : 0≤k) :
    p^2-(min p (Real.sqrt (g*k)))^2=max 0 (p^2-g*k) := by
  have hh := Real.sq_sqrt (mul_nonneg hg hk)
  rcases le_total p (Real.sqrt (g*k)) with h|h
  · rw [min_eq_left h,sub_self,max_eq_left]
    linarith only [hh,pow_le_pow_left₀ hp h 2]
  rw [min_eq_right h,hh,max_eq_right]
  linarith only [hh,pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2]

end Planar.LX
