module

public import Uniq.Union
public import Uniq.Interior

@[expose] public section

/- Axioms of the main theorems of the library and of the results they rest on. The axioms of the two
compared theorems are checked by the comparator. -/

#print axioms Uniq.isSetOfUniqueness_of_forall_isClosed_subset
#print axioms Uniq.isSetOfUniqueness_iUnion_of_borel
#print axioms Uniq.isSetOfUniqueness_union_iUnion_of_borel
#print axioms Uniq.exists_suppIn_of_tendsto
#print axioms Uniq.removable
#print axioms Uniq.key_estimate
#print axioms Uniq.window_estimate
#print axioms Uniq.multiplier
#print axioms Uniq.dense_split
#print axioms Uniq.tree_lemma
#print axioms Uniq.borel_determinacy_interface
