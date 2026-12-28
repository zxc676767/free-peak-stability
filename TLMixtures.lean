import TSSharp
import TFOne

/-! Every positive weight of a maximizing clip in the one-dimensional
mixture is attained by an actual density at any prescribed peak. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension MT TS
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}

def mixture (s a θ t : ℝ) :=
  θ*TF.U (interval s) 1 (weight s) a t + (1-θ)*TF.T (interval s) 1 (weight s) t

theorem mixture_attained (hs : 0 < 1+s) (hm : 0 < m) (ha : a ∈ insert 0 (interval s))
    (he : TS.ratio 1 s a = best 1 s) (hθ : θ ∈ Ioc (0:ℝ) 1) :
    ∃ (f : Space 1 → ℝ) (c : ℝ), 0 < c ∧ Law s f ∧ M f = m ∧
      (∀ t ∈ interval s, BP.K s f t = Metric.closedBall 0 (c * mixture s a θ t)) ∧
      TF.Mix (interval s) 1 (weight s) (fun t => radius s f t^1) a θ ∧
      0 < deficit 1 s f ∧ TD.dist s f = best 1 s * deficit 1 s f := by
  have hs' : 0 < 1+((1:ℕ):ℝ)*s := by simpa using hs
  have h := MT.model one_pos hs'
  obtain ⟨had,hma⟩ := TF.mix_adm h ha ⟨hθ.1.le,hθ.2⟩
  have hp (t : ℝ) (ht : t ∈ interval s) : 0 < mixture s a θ t := by
    unfold mixture TF.U TF.T
    exact add_pos_of_pos_of_nonneg (mul_pos hθ.1 (div_pos (h.clip_pos ha ht) (h.mass_pos ha)))
      (mul_nonneg (sub_nonneg.mpr hθ.2) (div_pos (pow_pos ht.1 _) h.J_pos).le)
  have hi : (∫ y in Ioi (0:ℝ), pR 1 s (mixture s a θ) y) = 1 := by
    rw [TF.mass,weighted] at hma
    simp only [pR,pow_one,mul_comm (Real.exp _)]
    exact hma
  obtain ⟨f,c,hc,hf,hp',_,_,hr,hk,_⟩ := realize_pR one_pos hm hp had.mono had.conc hi
  have hmix : TF.Mix (interval s) 1 (weight s) (fun t => radius s f t^1) a θ := by
    intro t ht
    simp only [pow_one]
    exact hr ht
  have hd : 0 < deficit 1 s f := by
    rw [deficit,← TL.d_eq hf one_pos hs',(hmix.scale (domain s) hθ.1.le (time s)).2]
    exact mul_pos hθ.1 (h.d_pos ha)
  exact ⟨f,c,hc,hf,hp',hk,hmix,hd,(linear_eq hf one_pos hs' hd).mpr
    ⟨a,ha,he,θ,hθ,Or.inl rfl,hmix⟩⟩

end Planar.TL
