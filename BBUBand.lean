import BBUShell
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}


theorem mono_cut (h : u≤v) : cut n v ⊆ cut n u :=
  fun x hx => ⟨hx.1,le_trans (show |total n x|≤width n v from hx.2) (sub_le_sub_left h _)⟩

theorem outer (h : ε≤v) : tent n ε u v ⊆ cut n ε := by
  intro x hx
  refine ⟨hx.1,abs_le.mpr ⟨(neg_le_neg (sub_le_sub_left h _)).trans hx.2.2.1,?_⟩⟩
  have hd := hx.2.1
  unfold depth at hd
  linarith

theorem slope (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (he : ε≤z) (hz : z<1) :
    z^n - ε^n ≤ (n:ℝ)*(z-ε) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr he)
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun i _ =>
      mul_le_one₀ (pow_le_one₀ (hε.1.le.trans he) hz.le)
        (pow_nonneg hε.1.le _) (pow_le_one₀ hε.1.le hε.2.le)
    _ = _ := by simp

theorem diff_le (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (he : ε≤z) (hz : z<1)
    (hk : K⊆cut n ε) (hw : cut n z⊆W) :
    volume.real (K \ W) ≤ 2*(n:ℝ)/(n.factorial:ℝ)*(z-ε) := by
  refine (measureReal_mono (show K \ W ⊆ cut n ε \ cut n z from
    fun _ h => ⟨hk h.1,fun h' => h.2 (hw h')⟩)
    (measure_ne_top_of_subset diff_subset (cut_compact n ε).measure_lt_top.ne)).trans ?_
  rw [measureReal_diff (mono_cut he) (cut_compact _ _).measurableSet
    (cut_compact _ _).measure_lt_top.ne,cut_volume hn hε,
    cut_volume hn (show z∈Ioo (0:ℝ) 1 from ⟨hε.1.trans_le he,hz⟩)]
  have h := mul_le_mul_of_nonneg_left (slope n hε he hz)
    (show 0≤2/(n.factorial:ℝ) by positivity)
  convert h using 1 <;> ring

theorem band (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hu : ε<u) (hu' : u<1)
    (hv : ε<v) (hv' : v<1) (he : ε<ρ) (he' : ρ<1) :
    let R := 2*(n:ℝ)/(n.factorial:ℝ)*((u-ε)+(v-ε)+(ρ-ε))
    volume.real (cut n ρ \ tent n ε u v) ≤ R ∧ volume.real (tent n ε u v \ cut n ρ) ≤ R := by
  let z := max (max u v) ρ
  have ha : u≤z := (le_max_left u v).trans (le_max_left _ _)
  have hb : v≤z := (le_max_right u v).trans (le_max_left _ _)
  have hc : ρ≤z := le_max_right _ _
  have hz : z<1 := max_lt (max_lt hu' hv') he'
  have h : z-ε≤(u-ε)+(v-ε)+(ρ-ε) := by
    rw [sub_le_iff_le_add]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have h' := mul_le_mul_of_nonneg_left h (show 0≤2*(n:ℝ)/(n.factorial:ℝ) by positivity)
  exact ⟨(diff_le hn hε (hu.le.trans ha) hz (mono_cut he.le) (inner hε.1 hu ha hb)).trans h',
    (diff_le hn hε (hu.le.trans ha) hz (outer hv.le) (mono_cut hc)).trans h'⟩

end Planar.BBU
