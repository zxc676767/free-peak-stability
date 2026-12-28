import PGRadial
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}
open LD NJ LY OD
variable {G : Profile₂} {X A : Set (Space 2)} {z x : Space 2}
  {M : LP.Data (σ 2)} {b₀ : Dir 2 → ℝ}
open JS LU JGTV ND Ref LK NA
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b' : ℕ → Space 2}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem hom_of_limit (hl : OC.Limit s u v F m o b' X U) : Hom U := by
  obtain ⟨_,_,ha,hb,_,_,_,_,_,ht⟩ := hl
  intro p t h
  have he (q : Dual 2) := ht id strictMono_id (fun _ => q) q tendsto_const_nhds
  apply tendsto_nhds_unique (he (t • p))
  refine ((he p).const_mul t).congr' (Eventually.of_forall fun j => ?_)
  exact (OC.pair_smul (ha j) (hb j) p h).symm

theorem Chart.test {hk : PR.Solid X} {hz : z∈interior X}
    (hc : Chart (prof hk hz) e M) : M.test e (fun _ => 1) X := by
  intro A ha
  simp only [one_mul]
  rw [integral_congr_ae (hc.support ha),LH.symm A X]
  exact (PF.variation_mixed hk hz ha).symm

theorem mean_zero (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b' X U) (hk : PR.Solid X) (hz : z∈interior X) :
    variation (prof hk hz) U=0 := by
  obtain ⟨e,_⟩ := coordinates₂
  obtain ⟨M,hc⟩ := representation (prof hk hz) e
  have hw : Weight (σ 2) (fun _ => 1) 1 :=
    ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := tendsto_nhds_unique (converges hs h hl hw hc.test)
    (limit_view hs h hl (LH.body hk))
  have hsum : LH.Summand X X 2 := ⟨X,LH.body hk,fun _ _ => by ring⟩
  have hb := OC.bound hs h hl (LH.body hk) (by norm_num) hsum
  have hv := hl.2.2.2.2.2.2.1
  rw [LH.length,LH.diag hk,hv,one_pow,sub_self,Real.sqrt_zero,abs_nonpos_iff] at hb
  rw [hb] at he
  simp only [act,one_mul] at he
  rw [integral_congr_ae (hc U (hom_of_limit hl))] at he
  have hn : 0<width s u v := sub_pos.mpr (LA.w_strict (s:=s) le_rfl h.lo h.hi)
  exact (div_eq_zero_iff.mp he).resolve_right hn.ne'
end Planar.PG
