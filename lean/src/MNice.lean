import MCharge
import MPlane
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}

theorem tauZero (u : Plane → Plane) (s : Plane) : ‖tauOut u s‖ = 1 ∨ tauOut u s = 0 := by
  classical
  unfold tauOut
  split
  · rename_i h;exact Or.inl h.choose_spec.1
  · exact Or.inr rfl

/-- uniform bounds in a chart near a point of `S` -/
theorem Curve.nice (h : Curve u K S c) {s₀ : Plane} (m₀ : s₀ ∈ S) (g : ArcChart F[u] s₀) :
    ∃ r > (0:ℝ), ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∃ S₁, IsCompact S₁ ∧ r ≤ g.r ∧
      (∀ s ∈ S₁, X (jacobian u s) = c ∧ |Y (jacobian u s)| < c) ∧
      ∀ w ∈ ball (s₀ g.i) r, g.σ w ∈ S₁ ∧ ContDiffAt ℝ 2 g.σ w ∧ ‖tauOut u (g.σ w)‖ = 1 ∧
        ContDiffAt ℝ 1 (tauOut u ∘ g.σ) w ∧ ContinuousAt (psiOut u) (g.σ w) ∧ m ≤ psiOut u (g.σ w) ∧
        m ≤ rayAlpha g.σ (tauOut u ∘ g.σ) w ∧ ContinuousAt (rayAlpha g.σ (tauOut u ∘ g.σ)) w ∧
        |areaSign 0 (deriv (tauOut u ∘ g.σ) w) (tauOut u (g.σ w))| ≤ M ∧
        (Y (jacobian u (g.σ w))+c)*rayAlpha g.σ (tauOut u ∘ g.σ) w ≤ M := by
  set w₀ := s₀ g.i
  have b₀ : w₀ ∈ ball w₀ g.r := mem_ball_self g.hr
  have e₀ : g.σ w₀ = s₀ := g.back s₀ (by rw [dist_self];exact g.hr) rfl
  have cσ := (g.smooth _ b₀).1
  have J := jacSmooth (h.hs.of_le (by simp) : ContDiff ℝ 1 u)
  have tS : ContDiffAt ℝ 2 (tauOut u) (g.σ w₀) := by rw [e₀];exact h.tauSmooth m₀
  have t2 : ContDiffAt ℝ 2 (tauOut u ∘ g.σ) w₀ := tS.comp w₀ cσ
  have fS : ContDiffAt ℝ 2 F[u] (g.σ w₀) := by rw [e₀];exact h.sm s₀ m₀
  have pe : ∀ᶠ x in 𝓝 (g.σ w₀), ContinuousAt (psiOut u) x := by
    filter_upwards [tS.eventually (by simp),fS.eventually (by simp)] with x a b
    exact ((ContDiffAt.continuousAt_fderiv b (by simp)).clm_apply a.continuousAt).neg
  have aC {w} (a : ContDiffAt ℝ 2 g.σ w) (b : ContDiffAt ℝ 2 (tauOut u ∘ g.σ) w) :
      ContinuousAt (rayAlpha g.σ (tauOut u ∘ g.σ)) w := by
    have d : ContinuousAt (deriv g.σ) w :=
      (ContDiffAt.continuousAt_fderiv a (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))
    have t := b.continuousAt
    unfold rayAlpha areaSign
    fun_prop
  have tC : ContinuousAt (fun w => |areaSign 0 (deriv (tauOut u ∘ g.σ) w) (tauOut u (g.σ w))|) w₀ := by
    have d : ContinuousAt (deriv (tauOut u ∘ g.σ)) w₀ :=
      (ContDiffAt.continuousAt_fderiv t2 (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))
    have t : ContinuousAt (fun w => tauOut u (g.σ w)) w₀ := t2.continuousAt
    unfold areaSign
    fun_prop
  have a₀ : 0 < rayAlpha g.σ (tauOut u ∘ g.σ) w₀ := h.alphaPos m₀ g b₀ (by rw [e₀];exact m₀)
  have p₀ : 0 < psiOut u (g.σ w₀) := by
    rw [e₀];have := (h.tauSpec m₀).2.2;unfold psiOut;linarith
  have yC : ContinuousAt (fun w => (Y (jacobian u (g.σ w))+c)*rayAlpha g.σ (tauOut u ∘ g.σ) w) w₀ := by
    have : ContinuousAt (fun w => Y (jacobian u (g.σ w))) w₀ :=
      (Yc.comp J).continuousAt.comp cσ.continuousAt
    exact (this.add continuousAt_const).mul (aC cσ t2)
  have nC : ∀ᶠ w in 𝓝 w₀, ‖tauOut u (g.σ w)‖ = 1 := by
    have q : ContinuousAt (fun w => ‖tauOut u (g.σ w)‖) w₀ := t2.continuousAt.norm
    have o : ‖tauOut u (g.σ w₀)‖ = 1 := by rw [e₀];exact (h.tauSpec m₀).1
    filter_upwards [q.eventually (lt_mem_nhds (show (1/2:ℝ) < ‖tauOut u (g.σ w₀)‖ by rw [o];norm_num))] with w hw
    rcases tauZero u (g.σ w) with z|z
    · exact z
    · rw [z,norm_zero] at hw;norm_num at hw
  let M := max (|areaSign 0 (deriv (tauOut u ∘ g.σ) w₀) (tauOut u (g.σ w₀))|+1)
    ((Y (jacobian u (g.σ w₀))+c)*rayAlpha g.σ (tauOut u ∘ g.σ) w₀+1)
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  let m := min (psiOut u (g.σ w₀)/2) (rayAlpha g.σ (tauOut u ∘ g.σ) w₀/2)
  have hm : 0 < m := by positivity
  have pc := pe.self_of_nhds
  have ev : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ 2 g.σ w ∧ ‖tauOut u (g.σ w)‖ = 1 ∧
      ContDiffAt ℝ 2 (tauOut u ∘ g.σ) w ∧ ContinuousAt (psiOut u) (g.σ w) ∧ m ≤ psiOut u (g.σ w) ∧
      m ≤ rayAlpha g.σ (tauOut u ∘ g.σ) w ∧
      |areaSign 0 (deriv (tauOut u ∘ g.σ) w) (tauOut u (g.σ w))| ≤ M ∧
      (Y (jacobian u (g.σ w))+c)*rayAlpha g.σ (tauOut u ∘ g.σ) w ≤ M := by
    have pσ : ContinuousAt (fun w => psiOut u (g.σ w)) w₀ :=
      ContinuousAt.comp (g := psiOut u) (f := g.σ) pc cσ.continuousAt
    filter_upwards [cσ.eventually (by simp),nC,t2.eventually (by simp),cσ.continuousAt.eventually pe,
      pσ.eventually (lt_mem_nhds (show m < _ from (min_le_left _ _).trans_lt (half_lt_self p₀))),
      (aC cσ t2).eventually (lt_mem_nhds (show m < _ from (min_le_right _ _).trans_lt (half_lt_self a₀))),
      tC.eventually (gt_mem_nhds (show _ < M from lt_max_of_lt_left (lt_add_one _))),
      yC.eventually (gt_mem_nhds (show _ < M from lt_max_of_lt_right (lt_add_one _)))] with w a b c d e f i j
    exact ⟨a,b,c,d,e.le,f.le,i.le,j.le⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ev
  let r' := min r (g.r/2)
  have gr := g.hr
  have sb : closedBall w₀ (g.r/2) ⊆ ball w₀ g.r := closedBall_subset_ball (by linarith)
  refine ⟨r',by positivity,m,hm,M,hM,g.σ '' closedBall w₀ (g.r/2),
    (isCompact_closedBall _ _).image_of_continuousOn fun w m =>
      (g.smooth w (sb m)).1.continuousAt.continuousWithinAt,
    (min_le_right _ _).trans (by linarith),?_,?_⟩
  · rintro _ ⟨w,m,rfl⟩
    have l : X (jacobian u (g.σ w)) = c := (g.smooth w (sb m)).2.2.trans (h.lev _ m₀)
    exact ⟨l,h.n1 _ l⟩
  · intro w mw
    obtain ⟨a,b,c,d,e,f,i,j⟩ := sub (ball_subset_ball (min_le_left _ _) mw)
    exact ⟨⟨w,ball_subset_closedBall (ball_subset_ball (min_le_right _ _) mw),rfl⟩,a,b,c.of_le (by norm_num),d,e,f,aC a c,i,j⟩
#print axioms Curve.nice
