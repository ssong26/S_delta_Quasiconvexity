import GNull
import Mathlib.MeasureTheory.Measure.Hausdorff
open scoped ContDiff
open Set Filter Topology MeasureTheory
noncomputable section
namespace Morrey
def lineBase (u : Plane → Plane) (K : Set Plane) (c : ℝ) :=
  chartBase (lineDomain u K c) (lineMark u K c)
def lineMass (u v : Plane → Plane) (K : Set Plane) (c : ℝ) :=
  endWeight (lineDomain u K c) (lineMark u K c) (edgeM u v K c)
def costSlice (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) (x : Plane) :=
  sliceW u K c β j.1 x * -Gc c (jacobian u x)
def bill (u : Plane → Plane) (K : Set Plane) (c β : ℝ) (j : Patch) :=
  ∫ x, costSlice u K c β j x ∂liveMeasure u K c β j

