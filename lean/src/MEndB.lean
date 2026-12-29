import MEndA
import FLive
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K S : Set Plane} {c : ℝ} {A : Mat}
variable {γ : ℝ} {P P₀ : Set Plane} {L : Plane → ℝ}

theorem fderivPer (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (x : Plane) (n : Z) :
    fderiv ℝ u (x+shift n) = fderiv ℝ u x := by
  have h := ((hs.differentiable one_ne_zero) (x+shift n)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (shift n))
  have e : u ∘ (fun z => id z + shift n) = fun z => u z + action A (shift n) :=
    funext fun z => hp z n
  rw [e] at h
  have l := h.fderiv
  rw [fderiv_add_const] at l
  simpa using l.symm

theorem levelPer (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (x : Plane) (n : Z) :
    fderiv ℝ F[u] (x+shift n) = fderiv ℝ F[u] x := by
  have : (fun y => F[u] (y+shift n)) = F[u] := funext fun y => by simp only [jacPeriodic hs hp]
  rw [← fderiv_comp_add_right,this]

theorem tauPer (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (x : Plane) (n : Z) :
    tauOut u (x+shift n) = tauOut u x := by
  classical
  let pick := fun Q : Plane → Prop => if h : ∃ t, Q t then h.choose else (0:Plane)
  let Q := fun s t : Plane => ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s) ∧ fderiv ℝ F[u] s t < 0
  have e (s) : tauOut u s = pick (Q s) := by unfold tauOut pick Q;congr
  rw [e,e]
  congr 1
  funext t
  unfold Q
  rw [fderivPer hs hp,levelPer hs hp,jacPeriodic hs hp]

theorem rayPer (p q w : Plane) : rayDir (p+w) (q+w) = rayDir p q := by
  simp only [rayDir,dist_add_right,add_sub_add_right_eq_sub]

theorem imgPer (hp : AffPer A u) (p q : Plane) (n : Z) :
    rayDir (u (p+shift n)) (u (q+shift n)) = rayDir (u p) (u q) := by
  unfold AffPer at hp
  rw [hp,hp,rayPer]

theorem slackPer (hp : AffPer A u) (p q : Plane) (n : Z) :
    slack u c (p+shift n) (q+shift n) = slack u c p q := by
  unfold AffPer at hp
  simp only [slack,hp,dist_add_right]

theorem tiltPer (hs : ContDiff ℝ 1 u) (hp : AffPer A u) (p q : Plane) (n : Z) :
    tilt u c (p+shift n) (q+shift n) = tilt u c p q := by
  unfold tilt
  rw [imgPer hp,rayPer,fderivPer hs hp]

theorem pairOuter (hk : allowed u c K) (hp : AffPer A u) {z : EndIndex} (hz : z ∈ activeEnds (lineS u K c)) :
    outerPair u K c (tilePair u K c z).1 (tilePair u K c z).2 := by
  obtain ⟨p,q,e,a,b,_⟩ := lineOuter (show z.2.1 ∈ lineDomain u K c z.1 from hz.1)
  have key : ∃ x y, bothEnds (lineMark u K c) z = mark x y ∧ outerPair u K c x y := by
    unfold bothEnds
    rw [e]
    split
    · exact ⟨q,p,markReverse p q,b⟩
    · exact ⟨p,q,rfl,a⟩
  obtain ⟨x,y,f,o⟩ := key
  rw [tileMark] at f
  obtain ⟨n,g,g'⟩ := (markSame _ _ _ _).mp f
  rw [g,g']
  exact shiftOuter hp hk.2.1 o n

theorem Inward.endFacts (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) (hp : AffPer A u) {z : EndIndex}
    (hz : z ∈ activeEnds (lineS u K c)) {n : Z} (m : (tilePair u K c z).1+shift n ∈ P)
    (t : tilt u c (tilePair u K c z).1 (tilePair u K c z).2 ≤ 0) :
    let p := (tilePair u K c z).1
    let q := (tilePair u K c z).2
    rayDir p q = tauOut u p ∧ fderiv ℝ u p (rayDir p q) = c • rayDir (u p) (u q) ∧
      L (p+shift n) ≤ dist p q := by
  intro p q
  have C := h.crv
  have h1 : ContDiff ℝ 1 u := C.hs.of_le (by simp)
  have o := shiftOuter hp C.hk.2.1 (pairOuter C.hk hp hz) n
  set s := p+shift n with hs'
  set r := q+shift n
  change outerPair u K c s r at o
  have t' : tilt u c s r ≤ 0 := by rw [tiltPer h1 hp];exact t
  have lv := h.noOut s m r o.2.1 o.2.2.1 o.2.2.2.1 (t'.trans hγ)
  obtain ⟨a,b⟩ := C.inDir (h.P₀S (h.PP m)) o.2.2.1 o.2.2.2.1 lv.le t'
  refine ⟨?_,?_,?_⟩
  · rw [rayPer,tauPer h1 hp] at a;exact a
  · rw [rayPer,imgPer hp,fderivPer h1 hp] at b;exact b
  · obtain ⟨x,mx,nx,sx,lx,tx,ex⟩ := h.far s (h.PP m)
    have a' := (C.inDir (h.P₀S (h.PP m)) nx sx lx tx).1
    have := o.2.2.2.2 x mx sx (a'.trans a.symm)
    rw [ex,dist_add_right] at this
    exact this

theorem Inward.endIndex (h : Inward u K S c γ P P₀ L) (hγ : 0 ≤ γ) (hA : X A ≤ 1) (hp : AffPer A u)
    (hv : LipschitzWith c.toNNReal v) (eq : EqOn v u K) {s : Plane} (m : s ∈ P) (n : Z)
    (tile : s-shift n ∈ unitTile) :
    ∃ z ∈ activeEnds (lineS u K c), (tilePair u K c z).1 = s-shift n ∧
      tilt u c (tilePair u K c z).1 (tilePair u K c z).2 ≤ 0 := by
  have C := h.crv
  have h1 : ContDiff ℝ 1 u := C.hs.of_le (by simp)
  obtain ⟨y,a,b,_,t,cl⟩ := h.segment hγ hA hp m
  have cl' : ∀ r ∈ K, slack u c y r = 0 → slack u c s r = 0 → areaSign y s r = 0 := by
    intro r mr x w
    have := cl r mr w x
    simp only [areaSign] at this ⊢;linarith
  have key : ∃ z ∈ activeEnds (lineS u K c), bothEnds (lineMark u K c) z = mark s y := by
    have ne : s-y ≠ 0 := sub_ne_zero.mpr a.2.2.1
    have dir : positiveDir (s-y) ∨ positiveDir (y-s) := by
      unfold positiveDir
      simp only [PiLp.sub_apply]
      rcases lt_trichotomy (s 0-y 0) 0 with x|x|x
      · right;left;linarith
      · rcases lt_trichotomy (s 1-y 1) 0 with w|w|w
        · right;right;constructor <;> linarith
        · exfalso;apply ne;ext i;fin_cases i <;> simp <;> linarith
        · left;right;exact ⟨x,w⟩
      · left;left;exact x
    rcases dir with d|d
    · obtain ⟨i,w,mw,e⟩ := mem_iUnion.mp (cleanCover hv C.cp eq a b cl d)
      exact ⟨(i,w,false),mw,by simp only [bothEnds,Bool.false_eq_true,if_false];exact e⟩
    · obtain ⟨i,w,mw,e⟩ := mem_iUnion.mp (cleanCover hv C.cp eq b a cl' d)
      exact ⟨(i,w,true),mw,by simp only [bothEnds,if_true];rw [e,markReverse]⟩
  obtain ⟨z,hz,e⟩ := key
  rw [tileMark] at e
  obtain ⟨k,g,g'⟩ := (markSame _ _ _ _).mp e
  have p1 : proj (tilePair u K c z).1 = proj (s-shift n) := by
    rw [g,projShift,← projShift (s-shift n) n,sub_add_cancel]
  refine ⟨z,hz,tileEq (tileUnique _).1 tile p1,?_⟩
  rw [g,g',tiltPer h1 hp];exact t
#print axioms Inward.endFacts
#print axioms Inward.endIndex
