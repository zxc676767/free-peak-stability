import OPFactor
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}

open NJ
variable {W : Edge n} {ω η : Dir n}

/-- The factor is in L² for the actual pushforward of angular measure,
which may be singular and may have atoms. -/
def Factored (K : Set (Space n)) (z : Space n) (W : Edge n) :=
  ∃ U : Dual n → ℝ, Measurable U ∧ MemLp U 2 ((σ n).map (nu K z)) ∧
    ∀ᵐ ω ∂σ n, U (nu K z ω) = nu K z ω (W ω)

theorem factor_iff (hK : PR.Solid K) (hz : z ∈ interior K) :
    Factored K z W ↔ ∃ S : Set (Dir n), (∀ᵐ ω ∂σ n, ω∈S) ∧
      ∀ ω∈S, ∀ η∈S, nu K z ω = nu K z η → nu K z ω (W ω) = nu K z η (W η) := by
  constructor
  · rintro ⟨U,_,_,hu⟩
    exact ⟨_,hu,fun _ hω _ hη he => Eq.trans (Eq.symm hω) ((congrArg U he).trans hη)⟩
  intro hs
  have hp : AEMeasurable (nu K z) (σ n) := by
    unfold nu
    simp only [dif_pos (And.intro hK hz)]
    exact norm_meas _
  have hw := eval_meas hp ((Lp.stronglyMeasurable W).measurable.aemeasurable)
  obtain ⟨U,hU,hu⟩ := measurable_factor hp hw hs
  refine ⟨U,hU,(memLp_map_measure_iff hU.aestronglyMeasurable hp).mpr ?_,hu⟩
  let J := prof hK hz
  obtain ⟨M,hM,hb⟩ := LD.profile_bound J
  have hh : LD.closeTo J (fun _ => J) := by simp [LD.closeTo]
  obtain ⟨_,hm⟩ := (hb _ hh).exists
  have hf := (Lp.memLp W).norm.const_mul M
  refine hf.mono' (hU.comp_aemeasurable hp).aestronglyMeasurable ?_
  filter_upwards [hu,hm,LD.normal_ae J] with ω hω hh' hω'
  rw [Function.comp_apply,hω]
  refine ((nu K z ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [nu,dif_pos (And.intro hK hz)]
  exact hh'.2 _ hω'.1

theorem strict_injective (hK : PR.Solid K) (hz : z ∈ interior K)
    (h : StrictConvex ℝ K)
    (hω : LD.Contact (prof hK hz) ω p) (hη : LD.Contact (prof hK hz) η p) :
    ω = η := by
  let J := prof hK hz
  let u := radius K z ω • ω.1
  let v := radius K z η • η.1
  have hu : z+u ∈ K := ray_mem hK hz ω _ ⟨radius_pos hK hz _,le_rfl⟩
  have hv : z+v ∈ K := ray_mem hK hz η _ ⟨radius_pos hK hz _,le_rfl⟩
  have he : u=v := by
    by_contra hn
    have hi := h hu hv (fun e => hn (add_left_cancel e))
      (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul] at hi
    let w := (1/2:ℝ) • u + (1/2:ℝ) • v
    have hw : w ∈ interior J.body := by
      change w ∈ interior (center K z)
      rw [center_int]
      exact hi
    have hg := (gauge_lt_one_iff_mem_interior J.hc
      (mem_interior_iff_mem_nhds.mp J.hi)).mpr hw
    have ht := (LD.below J hω.1 w).trans_lt hg
    have hp : p u = 1 := by rw [show u = radius K z ω • ω.1 from rfl,map_smul,smul_eq_mul];exact hω.2
    have hq : p v = 1 := by rw [show v = radius K z η • η.1 from rfl,map_smul,smul_eq_mul];exact hη.2
    simp only [w,map_add,map_smul,smul_eq_mul,hp,hq] at ht
    norm_num at ht
  have hr := congrArg norm he
  simp only [u,v,norm_smul,Real.norm_of_nonneg (radius_pos hK hz _).le,
    norm_eq_of_mem_sphere,mul_one] at hr
  unfold u v at he
  rw [hr] at he
  exact Subtype.ext (smul_right_injective (Space n) (radius_pos hK hz η).ne' he)

theorem strict_factor (hK : PR.Solid K) (hz : z ∈ interior K)
    (h : StrictConvex ℝ K) (W : Edge n) : Factored K z W := by
  apply (factor_iff hK hz).mpr
  let J := prof hK hz
  refine ⟨{ω | LD.Contact J ω (nu K z ω)},?_,?_⟩
  · filter_upwards [LD.normal_ae J] with ω hω
    simpa only [mem_setOf_eq,nu,dif_pos (And.intro hK hz)] using hω.1
  intro ω hω η hη he
  have hh := strict_injective hK hz h (p:=nu K z ω) hω (by rw [he];exact hη)
  rw [hh]

end Planar.OP
