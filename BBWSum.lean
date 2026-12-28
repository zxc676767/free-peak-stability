import BBWQuote
import BBWMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c b u a r R P y t d C : ℝ} {A K U W : Set (Space n)}
  {D : ℕ → ℝ} {L : ℕ → Set (Space n)} {X : ℕ → ℝ → Set (Space n)}
  {k B : ℕ → ℝ → ℝ} {ι : Type*} [Fintype ι]

theorem Quote.add {B' : ℕ → ℝ → ℝ} (hb : Quote B P) (hb' : Quote B' R) :
    Quote (fun j y => B j y + B' j y) (P+R) := by
  obtain ⟨g,hg,hp,hg'⟩ := hb
  obtain ⟨f,hf,hr,hf'⟩ := hb'
  refine ⟨fun y => g y+f y,hg.add hf,by rw [integral_add hg hf];exact add_le_add hp hr,?_⟩
  intro y hy l hl
  let t := (g y+f y-l)/2
  have h : 0<t := half_pos (sub_pos.mpr hl)
  filter_upwards [hg' y hy _ (sub_lt_self _ h),hf' y hy _ (sub_lt_self _ h)] with j hj hj'
  unfold t at hj hj'
  linarith only [hj,hj']

omit [Fintype ι] in
theorem Quote.sum {f : ι → ℕ → ℝ → ℝ} {p : ι → ℝ} (h : ∀ i, Quote (f i) (p i))
    (S : Finset ι) :
    Quote (fun j y => ∑ i ∈ S, f i j y) (∑ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,fun _ _ _ hh => Eventually.of_forall fun _ => hh.le⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Quote.fatou {B' : ℕ → ℝ → ℝ} (h : Quote B P)
    (hi : ∀ᶠ j in atTop, IntegrableOn (B' j) (Ioi 0))
    (hB : ∀ᶠ j in atTop, ∀ y>0, 0≤B' j y)
    (hb : ∀ᶠ j in atTop, (∫ y in Ioi 0, B' j y)≤C)
    (hd : ∀ y>0, ∀ᶠ j in atTop, B j y ≤ B' j y) : P≤C := by
  obtain ⟨g,hg,hp,hg'⟩ := h
  by_contra! h'
  obtain ⟨l,hl,h₁⟩ := exists_between h'
  have ht := XT.fatou hi (hB.mono fun _ hj => (ae_restrict_mem measurableSet_Ioi).mono
    fun y hy => hj y hy) hg ((ae_restrict_mem measurableSet_Ioi).mono fun y hy r hr =>
      ((hg' y hy r hr).and (hd y hy)).mono fun _ hh => hh.1.trans hh.2) l (h₁.trans_le hp)
  obtain ⟨j,hj,hj'⟩ := (ht.and hb).exists
  exact not_le_of_gt hl (hj.trans hj')

end Planar.BBW
