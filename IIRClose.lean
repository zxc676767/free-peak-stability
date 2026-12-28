import IIRWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IIR
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

theorem lift (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hc : PR.Solid C) (hz : 0∈interior C) (hu : PR.Solid U) (hw : 0∈interior U)
    (δ : ℝ) (hf : Integrable F (σ n)) (hg : Integrable G (σ n)) (ha : Integrable A (σ n))
    (ht : ∀ ω, |(n:ℝ)*power K ω*(F ω-G ω)| ≤ A ω) :
    (∫ ω, price K C U δ F ω ∂σ n) ≤ (∫ ω, price K C U δ G ω ∂σ n) + ∫ ω, A ω ∂σ n := by
  have hl {J : Dir n → ℝ} (hj : Integrable J (σ n)) := price_l1 hn hk hi hc hz hu hw δ hj
  rw [←integral_add (hl hg) ha]
  refine integral_mono (hl hf) ((hl hg).add ha) fun ω => ?_
  simp only [price, Pi.add_apply]
  have he := abs_sub_le ((power U ω-power C ω)/δ) (n*power K ω*G ω) (n*power K ω*F ω)
  rw [abs_sub_comm (n*power K ω*G ω),←mul_sub] at he
  exact he.trans (add_le_add le_rfl (ht ω))

def Valid (K U : Set (Space n)) (p : Space n) (ε : ℝ) :=
  PR.Solid U ∧ 0∈interior U ∧ p∈U ∧ hausdorffDist K U<ε

def Possible (K : Set (Space n)) (S : ℕ → Set (Space n)) (d : ℕ → ℝ) (Z : ℕ → Space n)
    (F : Dir n → ℝ) :=
  ∀ e>0, ∀ᶠ j in atTop, ∃ U, Valid K U (Z j) e ∧
    (∫ ω, price K (S j) U (d j) F ω ∂σ n)<e

theorem close (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : OQ.Near K S) (hf : Integrable F (σ n))
    (ha : ∀ ε>0, ∃ G A : Dir n → ℝ, Integrable G (σ n) ∧ Integrable A (σ n) ∧
      (∀ ω, |(n:ℝ)*power K ω*(F ω-G ω)| ≤ A ω) ∧
      (∫ ω, A ω ∂σ n) < ε ∧ Possible K S d Z G) : Possible K S d Z F := by
  intro e he
  obtain ⟨G,A,hg,ha',ht,hm,hg'⟩ := ha _ (half_pos he)
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  filter_upwards [hss,hg' _ (half_pos he)] with j hj hu
  obtain ⟨U,⟨hu,hz,hp,hd⟩,hl⟩ := hu
  refine ⟨U,⟨hu,hz,hp,hd.trans (half_lt_self he)⟩,
    (lift hn hk hi (hs j) hj.1 hu hz (d j) hf hg ha' ht).trans_lt ?_⟩
  exact (add_lt_add hl hm).trans_eq (add_halves e)
end Planar.IIR