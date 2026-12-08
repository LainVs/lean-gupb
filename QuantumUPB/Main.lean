import QuantumUPB.Core
import QuantumUPB.LowerBound
import QuantumUPB.Tight334
import QuantumUPB.Tight334b
import QuantumUPB.Tight334c
import QuantumUPB.ParityBound
import QuantumUPB.Coupling334

namespace QuantumUPB

open HermitianDomain

/-! ## Flagship Theorems Exported by the `QuantumUPB` Pure-Kernel Formalization -/

/-- Unified structural characterization of any hypothetical size-16 GUPB in `K³ ⊗ K³ ⊗ K⁴`. -/
theorem gupb_334_m16_structure {K : Type u} [HermitianField K]
    {B : Fin 16 → ProdState3 K 3 3 4} (hg : IsTripartiteGUPB B) :
    (∀ i : Fin 16, orthDeg1 B i = 4 ∧ orthDeg2 B i = 4 ∧ orthDeg3 B i = 7) ∧
    (∀ i j : Fin 16, j ≠ i →
      ¬ (inner (B j).v1 (B i).v1 = zero ∧ inner (B j).v2 (B i).v2 = zero) ∧
      ¬ (inner (B j).v1 (B i).v1 = zero ∧ inner (B j).v3 (B i).v3 = zero) ∧
      ¬ (inner (B j).v2 (B i).v2 = zero ∧ inner (B j).v3 (B i).v3 = zero)) ∧
    (∀ u : Vec K 3, countProp (fun i => ∃ c : K, (B i).v1 = smulVec c u) ≤ 3) ∧
    (∀ u : Vec K 3, countProp (fun i => ∃ c : K, (B i).v2 = smulVec c u) ≤ 3) ∧
    (∀ u w : Vec K 4, countProp (fun i => ∃ a b : K, (B i).v3 = addVec (smulVec a u) (smulVec b w)) ≤ 6) ∧
    (∀ u : Vec K 4, countProp (fun i => ∃ c : K, (B i).v3 = smulVec c u) ≤ 5) :=
  ⟨fun i => gupb_334_m16_regular hg i,
   fun _ _ hij => gupb_334_m16_edge_disjoint hg hij,
   fun u => gupb_334_m16_line1_le_3 hg u,
   fun u => gupb_334_m16_line2_le_3 hg u,
   fun u w => gupb_334_m16_plane3_le_6 hg u w,
   fun u => gupb_334_m16_line3_le_5 hg u⟩

end QuantumUPB

#print axioms QuantumUPB.tilesUPB_is_bipartiteUPB
#print axioms QuantumUPB.checkTripartiteGUPB_sound
#print axioms QuantumUPB.tripartite_gupb_lower_bound
#print axioms QuantumUPB.gupb_334_ge_16
#print axioms QuantumUPB.tripartite_gupb_parity_bound
#print axioms QuantumUPB.gupb_345_ge_24
#print axioms QuantumUPB.gupb_334_m16_structure
#print axioms QuantumUPB.gupb_334_m16_c4_dichotomy_1
#print axioms QuantumUPB.gupb_334_m16_c4_dichotomy_2
#print axioms QuantumUPB.gupb_334_m16_twin1_same_g1_neighbors
#print axioms QuantumUPB.gupb_334_m16_twin1_orth_xor_2_3
#print axioms QuantumUPB.gupb_334_m16_twin1_common_g3_ge_4
#print axioms QuantumUPB.gupb_334_m16_twin1_common_g3_ge_2
