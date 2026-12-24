/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Erdős Problem 84

*Reference:* [erdosproblems.com/84](https://www.erdosproblems.com/84)

Let `f(n)` be the number of distinct cycle-length sets realised by graphs on `n`
vertices (cycle spectra). Erdős and Faudree asked whether `f(n) / 2^(n/2)` tends to
infinity. This statement is open. The statement below is a draft: it was
elaborated in a Mathlib project at Lean v4.36.0 but has not been checked against
the paper or the erdosproblems.com text, and it is not a proof.

Context: arXiv/Zenodo record 22966207 proves `f(n) > 19.61 * 2^(n/2)` for `n ≥ 1024`
and states that divergence remains open.
-/

namespace Erdos84

/-- The set of lengths of simple cycles occurring in the graph `G`. -/
def cycleLengths {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  {length | ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.length = length}

/-- The number of distinct cycle-length sets realised by graphs on `n` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  Set.ncard (Set.range (fun G : SimpleGraph (Fin n) => cycleLengths G))

/-- Erdős Problem 84 (open): `f(n) / 2^(n/2)` tends to infinity. -/
@[category research open, AMS 5]
theorem erdos_84 :
    Filter.Tendsto
      (fun n : ℕ => (f n : ℝ) / Real.rpow (2 : ℝ) ((n : ℝ) / 2))
      Filter.atTop Filter.atTop := by
  sorry

end Erdos84
