import ZVDiagonal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZW
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem peak (hk : PR.Solid Y) 
    (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    Tendsto G atTop (JS.near (m+2) s) ∧
    ∃ (p : ℕ → ℝ) (P : ℝ), 0<P ∧ Tendsto p atTop (𝓝 P) ∧
      ∀ᶠ j in atTop, M (G j)*volume.real (level (G j) 0) = p j*(l j)^(m+2) := by
  constructor
  · apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩),
      tendsto_principal.mpr (hG.mono fun _ hj => hj.1)⟩
    · have ht := he.mul ((hl'.mul hd').pow 2)
      rw [zero_mul,zero_pow (by decide : 2≠0),mul_zero] at ht
      refine ht.congr' (Eventually.of_forall fun j => ?_)
      exact div_mul_cancel₀ _ (pow_pos (mul_pos (hl j) (hd j)) _).ne'
    filter_upwards [he.eventually_const_lt hE] with j hj
    exact lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
  have hm := XU.peak_limit hk hr hl hl' hs hG
  have hv := hr.nearB.mass hk (fun j => (R j).G.H.right)
  have hp := ((hm.mul_const ((2:ℝ)^(m+2))).mul hv)
  refine ⟨_,_,mul_pos (mul_pos (one_div_pos.mpr (mul_pos hk.pos (FG.J_pos hs)))
    (by positivity)) hk.pos,hp,?_⟩
  filter_upwards [hG] with j hj
  have ha := (R j).G.H.left
  have hb := (R j).G.H.right
  have hmid : PR.Solid (OQ.mid (R j).A (R j).B) :=
    OQ.stable ha hb (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num)
  rw [hj.2 0 le_rfl,T_zero,Set.zero_smul_set hmid.nonempty,zero_add,
    NI.smul_volume _ (hl j).le,NI.smul_volume _ (by norm_num : (0:ℝ)≤2)]
  ring

end Planar.ZW
