import PCStrip
import PCGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NI
theorem cap (hK : K=cell L h) (hk : PR.Solid K) (hd : PR.Solid D)
    (ht : 0<t) (hτ : 0<τ) (z : Space n) (i : ι)
    (hr : r=volRadius (t • K+τ • D)) (hl : l≤t/r) (hR : t/r≤R) :
    Cap L h i (chart (t • K+τ • D) z) l R
      ((t*h i+τ*supVal D (L i)-L i z)/r) := by
  have hp : 0<r := hr.symm ▸ vol_pos (ON.solid_mix hk hd t hτ)
  obtain ⟨y,hy,he,hy'⟩ := sup_bound hd (L i)
  rw [chart,←hr,he]
  constructor
  · rintro _ ⟨_,⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
    dsimp only
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    simp only [smul_eq_mul,div_eq_mul_inv]
    have hh : L i u≤h i := (hK ▸ hu : u∈cell L h) i
    have hs := add_le_add (mul_le_mul_of_nonneg_left hh ht.le)
      (mul_le_mul_of_nonneg_left (hy' v hv) hτ.le)
    linarith only [mul_le_mul_of_nonneg_left hs (inv_pos.mpr hp).le]
  refine ⟨(-r⁻¹) • z+r⁻¹ • (τ • y),t/r,hl,hR,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨_,Set.add_mem_add (Set.smul_mem_smul_set (show u∈K by rwa [hK]))
      (Set.smul_mem_smul_set hy),?_⟩
    dsimp only
    rw [smul_add,smul_smul,smul_smul]
    rw [div_eq_inv_mul t r]
    abel
  simp only [map_add,map_smul,smul_eq_mul]
  ring

def Independent (L : ι → Dual n) (h w : ι → ℝ) :=
  ¬∃ (a : ℝ) (z : Space n), ∀ i, w i=a*h i+L i z

theorem Independent.quantitative [Fintype ι] (hI : Independent L h w) :
    ∃ e>0, ∀ (a : ℝ) (z : Space n), ∃ i, e≤|w i-(a*h i+L i z)| := by
  let T : ℝ × Space n →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v i => v.1*h i+L i v.2
      map_add' := by
        intro u v
        ext i
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
        ring
      map_smul' := by
        intro a v
        ext i
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,
          map_smul,smul_eq_mul]
        ring }
  have hw : w∉(LinearMap.range T) := by
    rintro ⟨⟨a,z⟩,he⟩
    exact hI ⟨a,z,fun i => congrFun he.symm i⟩
  obtain ⟨e,he,hs⟩ := Metric.isOpen_iff.mp (LinearMap.range T).closed_of_finiteDimensional.isOpen_compl w hw
  refine ⟨e,he,fun a z => ?_⟩
  by_contra! ha
  have hlt : dist w (T (a,z))<e := by
    rw [dist_eq_norm]
    exact (pi_norm_lt_iff he).mpr fun i => by rw [Real.norm_eq_abs];exact ha i
  exact hs (show T (a,z)∈ball w e from mem_ball.mpr ((dist_comm _ _).trans_lt hlt)) (show T (a,z)∈(LinearMap.range T) from ⟨_,rfl⟩)

end Planar.PC